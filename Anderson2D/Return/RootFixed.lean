module

public import Anderson2D.Return.TransferCells

/-!
# The fixed point of the root correction, §10.2.3

Sums over a product grid of cells, block bounds in the mixed norms `4/3,c → 4,c`, the a priori
bound behind (10.18), the Hilbert–Schmidt bound behind (10.19),
the weighted norm `‖·‖_⋄` of §10.2.3 and the iteration of the correction map.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Return

section Grid

open Anderson2D.Host

variable {l : ℕ}

/-- The decay weight `p_IJ = (1 + dist_grid(I, J))^{−s}` of §10.2.3. -/
def rootFixed_P (cg : CellGrid l) (s : ℕ) (I J : Fin cg.k₁ × Fin cg.k₂) : ℝ :=
  1 / (1 + (cellDist cg I J : ℝ)) ^ s

variable (cg : CellGrid l)

/-- The grid distance is symmetric. -/
theorem rootFixed_cellDist_comm (I J : Fin cg.k₁ × Fin cg.k₂) :
    cellDist cg I J = cellDist cg J I := by
  simp only [cellDist, transferSquares_finDist_comm I.1 J.1, transferSquares_finDist_comm I.2 J.2]

/-- The grid distance of a cell to itself is `0`. -/
theorem rootFixed_cellDist_self (I : Fin cg.k₁ × Fin cg.k₂) : cellDist cg I I = 0 := by
  simp [cellDist, transferSquares_finDist_self]

/-- The triangle inequality for the grid distance. -/
theorem rootFixed_cellDist_tri (I K J : Fin cg.k₁ × Fin cg.k₂) :
    cellDist cg I J ≤ cellDist cg I K + cellDist cg K J := by
  have h1 := transferSquares_finDist_triangle I.1 K.1 J.1
  have h2 := transferSquares_finDist_triangle I.2 K.2 J.2
  simp only [cellDist]
  omega

/-- The sum `∑_{r < n} (1 + r)^{−2} ≤ 2 − 2/(n + 1)`. -/
theorem rootFixed_inv_sq_sum (n : ℕ) :
    ∑ r ∈ Finset.range n, 1 / (1 + (r : ℝ)) ^ 2 ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : 1 / (1 + (n : ℝ)) ^ 2 ≤ 2 / ((n : ℝ) + 1) - 2 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

/-- On a cyclic label set, `∑_j (1 + finDist(i, j))^{−2} ≤ 4`. -/
theorem rootFixed_fin_sum (k : ℕ) (i : Fin k) :
    ∑ j : Fin k, 1 / (1 + (finDist i j : ℝ)) ^ 2 ≤ 4 := by
  classical
  have hval : ∀ a b : Fin k, (a - i).val = (b - i).val → a = b := fun a b h => by
    rw [transferSquares_sub_val, transferSquares_sub_val] at h
    have := a.isLt
    have := b.isLt
    have := i.isLt
    refine Fin.ext ?_
    split_ifs at h <;> omega
  have hval' : ∀ a b : Fin k, (i - a).val = (i - b).val → a = b := fun a b h => by
    rw [transferSquares_sub_val, transferSquares_sub_val] at h
    have := a.isLt
    have := b.isLt
    have := i.isLt
    refine Fin.ext ?_
    split_ifs at h <;> omega
  have hfib : ∀ r : ℕ, (Finset.univ.filter fun j : Fin k => finDist i j = r).card ≤ 2 := by
    intro r
    have h1 : (Finset.univ.filter fun j : Fin k => (j - i).val = r).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [Finset.mem_filter] at ha hb
      exact hval a b (ha.2.trans hb.2.symm)
    have h2 : (Finset.univ.filter fun j : Fin k => (i - j).val = r).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [Finset.mem_filter] at ha hb
      exact hval' a b (ha.2.trans hb.2.symm)
    calc _ ≤ ((Finset.univ.filter fun j : Fin k => (j - i).val = r) ∪
          (Finset.univ.filter fun j : Fin k => (i - j).val = r)).card := by
          refine Finset.card_le_card fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hj ⊢
          rw [finDist] at hj
          rcases min_choice (i - j).val (j - i).val with h | h <;> rw [h] at hj
          · exact Or.inr hj
          · exact Or.inl hj
      _ ≤ _ := (Finset.card_union_le _ _).trans (by omega)
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin k)), finDist i j ∈ Finset.range k := by
    intro j _
    rw [Finset.mem_range, finDist]
    exact lt_of_le_of_lt (min_le_left _ _) (i - j).isLt
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ r ∈ Finset.range k, ∑ j ∈ Finset.univ with finDist i j = r,
        1 / (1 + (finDist i j : ℝ)) ^ 2
      ≤ ∑ r ∈ Finset.range k, 2 * (1 / (1 + (r : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2],
          Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib r) (by positivity)
    _ = 2 * ∑ r ∈ Finset.range k, 1 / (1 + (r : ℝ)) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 2 * 2 := by
        refine mul_le_mul_of_nonneg_left ((rootFixed_inv_sq_sum k).trans ?_) (by norm_num)
        have : (0 : ℝ) ≤ 2 / ((k : ℝ) + 1) := by positivity
        linarith
    _ = 4 := by norm_num

/-- On a product grid, `∑_J (1 + dist_grid(I, J))^{−4} ≤ 16`. -/
theorem rootFixed_sum4 (I : Fin cg.k₁ × Fin cg.k₂) :
    ∑ J, 1 / (1 + (cellDist cg I J : ℝ)) ^ 4 ≤ 16 := by
  have hpt : ∀ J : Fin cg.k₁ × Fin cg.k₂, 1 / (1 + (cellDist cg I J : ℝ)) ^ 4 ≤
      1 / (1 + (finDist I.1 J.1 : ℝ)) ^ 2 * (1 / (1 + (finDist I.2 J.2 : ℝ)) ^ 2) := by
    intro J
    have ha : (finDist I.1 J.1 : ℝ) ≤ cellDist cg I J := by exact_mod_cast le_max_left _ _
    have hb : (finDist I.2 J.2 : ℝ) ≤ cellDist cg I J := by exact_mod_cast le_max_right _ _
    have h0 : (0 : ℝ) ≤ finDist I.1 J.1 := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ finDist I.2 J.2 := Nat.cast_nonneg _
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      one_mul]
    calc (1 + (finDist I.1 J.1 : ℝ)) ^ 2 * (1 + (finDist I.2 J.2 : ℝ)) ^ 2
        ≤ (1 + (cellDist cg I J : ℝ)) ^ 2 * (1 + (cellDist cg I J : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring
  calc ∑ J, 1 / (1 + (cellDist cg I J : ℝ)) ^ 4
      ≤ ∑ J : Fin cg.k₁ × Fin cg.k₂, 1 / (1 + (finDist I.1 J.1 : ℝ)) ^ 2 *
          (1 / (1 + (finDist I.2 J.2 : ℝ)) ^ 2) := Finset.sum_le_sum fun J _ => hpt J
    _ = (∑ j : Fin cg.k₁, 1 / (1 + (finDist I.1 j : ℝ)) ^ 2) *
          ∑ j : Fin cg.k₂, 1 / (1 + (finDist I.2 j : ℝ)) ^ 2 := by
        rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
    _ ≤ 4 * 4 := mul_le_mul (rootFixed_fin_sum _ _) (rootFixed_fin_sum _ _)
        (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    _ = 16 := by norm_num

/-- `p_IJ > 0`. -/
theorem rootFixed_P_pos (s : ℕ) (I J : Fin cg.k₁ × Fin cg.k₂) : 0 < rootFixed_P cg s I J := by
  unfold rootFixed_P
  positivity

/-- `p_IJ ≤ 1`. -/
theorem rootFixed_P_le_one (s : ℕ) (I J : Fin cg.k₁ × Fin cg.k₂) : rootFixed_P cg s I J ≤ 1 := by
  unfold rootFixed_P
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by have : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _; linarith)

/-- `p_IJ = p_JI`. -/
theorem rootFixed_P_comm (s : ℕ) (I J : Fin cg.k₁ × Fin cg.k₂) :
    rootFixed_P cg s I J = rootFixed_P cg s J I := by
  rw [rootFixed_P, rootFixed_P, rootFixed_cellDist_comm]

/-- `p` decreases in the exponent. -/
theorem rootFixed_P_anti {s t : ℕ} (h : s ≤ t) (I J : Fin cg.k₁ × Fin cg.k₂) :
    rootFixed_P cg t I J ≤ rootFixed_P cg s I J := by
  unfold rootFixed_P
  have : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) h)

/-- `∑_J p_IJ ≤ 16` for exponents `s ≥ 4`. -/
theorem rootFixed_P_sum {s : ℕ} (hs : 4 ≤ s) (I : Fin cg.k₁ × Fin cg.k₂) :
    ∑ J, rootFixed_P cg s I J ≤ 16 :=
  (Finset.sum_le_sum fun J _ => rootFixed_P_anti cg hs I J).trans (rootFixed_sum4 cg I)

/-- `p_IK p_KJ ≤ 2^s p_IJ (p_IK + p_KJ)`. -/
theorem rootFixed_P_mul (s : ℕ) (I K J : Fin cg.k₁ × Fin cg.k₂) :
    rootFixed_P cg s I K * rootFixed_P cg s K J ≤
      2 ^ s * rootFixed_P cg s I J * (rootFixed_P cg s I K + rootFixed_P cg s K J) := by
  unfold rootFixed_P
  set a : ℝ := 1 + (cellDist cg I K : ℝ)
  set b : ℝ := 1 + (cellDist cg K J : ℝ)
  set c : ℝ := 1 + (cellDist cg I J : ℝ)
  have ha : 1 ≤ a := by have : (0 : ℝ) ≤ cellDist cg I K := Nat.cast_nonneg _; linarith
  have hb : 1 ≤ b := by have : (0 : ℝ) ≤ cellDist cg K J := Nat.cast_nonneg _; linarith
  have hc : 1 ≤ c := by have : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _; linarith
  have htri : c ≤ a + b := by
    have := rootFixed_cellDist_tri cg I K J
    have h' : (cellDist cg I J : ℝ) ≤ cellDist cg I K + cellDist cg K J := by exact_mod_cast this
    simp only [a, b, c]
    linarith
  have ha0 : 0 < a ^ s := by positivity
  have hb0 : 0 < b ^ s := by positivity
  have hc0 : 0 < c ^ s := by positivity
  rcases le_total a b with hab | hab
  · have h1 : c ^ s ≤ 2 ^ s * b ^ s := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) s
    have h2 : 1 / b ^ s ≤ 2 ^ s * (1 / c ^ s) := by
      rw [mul_one_div, div_le_div_iff₀ hb0 hc0, one_mul]
      linarith
    calc 1 / a ^ s * (1 / b ^ s) ≤ 1 / a ^ s * (2 ^ s * (1 / c ^ s)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ s * (1 / c ^ s) * (1 / a ^ s) := by ring
      _ ≤ 2 ^ s * (1 / c ^ s) * (1 / a ^ s + 1 / b ^ s) := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · have h1 : c ^ s ≤ 2 ^ s * a ^ s := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) s
    have h2 : 1 / a ^ s ≤ 2 ^ s * (1 / c ^ s) := by
      rw [mul_one_div, div_le_div_iff₀ ha0 hc0, one_mul]
      linarith
    calc 1 / a ^ s * (1 / b ^ s) ≤ 2 ^ s * (1 / c ^ s) * (1 / b ^ s) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ 2 ^ s * (1 / c ^ s) * (1 / a ^ s + 1 / b ^ s) := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

/-- The convolution bound `∑_K p_IK p_KJ ≤ 2^s·32 p_IJ` for `s ≥ 4`. -/
theorem rootFixed_P_conv {s : ℕ} (hs : 4 ≤ s) (I J : Fin cg.k₁ × Fin cg.k₂) :
    ∑ K, rootFixed_P cg s I K * rootFixed_P cg s K J ≤ 2 ^ s * 32 * rootFixed_P cg s I J := by
  have h1 : ∑ K, rootFixed_P cg s K J ≤ 16 := by
    simp_rw [rootFixed_P_comm cg s _ J]
    exact rootFixed_P_sum cg hs J
  calc ∑ K, rootFixed_P cg s I K * rootFixed_P cg s K J
      ≤ ∑ K, 2 ^ s * rootFixed_P cg s I J * (rootFixed_P cg s I K + rootFixed_P cg s K J) :=
        Finset.sum_le_sum fun K _ => rootFixed_P_mul cg s I K J
    _ = 2 ^ s * rootFixed_P cg s I J *
          ((∑ K, rootFixed_P cg s I K) + ∑ K, rootFixed_P cg s K J) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 ^ s * rootFixed_P cg s I J * (16 + 16) := by
        have := rootFixed_P_pos cg s I J
        gcongr
        exact rootFixed_P_sum cg hs I
    _ = 2 ^ s * 32 * rootFixed_P cg s I J := by ring

/-- `√p_IJ ≤ (1 + dist_grid(I, J))^{−4}` for `s ≥ 8`. -/
theorem rootFixed_sqrtP_le {s : ℕ} (hs : 8 ≤ s) (I J : Fin cg.k₁ × Fin cg.k₂) :
    Real.sqrt (rootFixed_P cg s I J) ≤ 1 / (1 + (cellDist cg I J : ℝ)) ^ 4 := by
  have hg : (1 : ℝ) ≤ 1 + (cellDist cg I J : ℝ) := by
    have : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _; linarith
  rw [Real.sqrt_le_left (by positivity), div_pow, one_pow, ← pow_mul, rootFixed_P]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hg (by omega))

/-- The convolution bound `∑_K √p_IK √p_KJ ≤ 2^s·32 √p_IJ` for `s ≥ 8`. -/
theorem rootFixed_sqrtP_conv {s : ℕ} (hs : 8 ≤ s) (I J : Fin cg.k₁ × Fin cg.k₂) :
    ∑ K, Real.sqrt (rootFixed_P cg s I K) * Real.sqrt (rootFixed_P cg s K J) ≤
      2 ^ s * 32 * Real.sqrt (rootFixed_P cg s I J) := by
  have hsum : ∀ I' : Fin cg.k₁ × Fin cg.k₂, ∑ K, Real.sqrt (rootFixed_P cg s I' K) ≤ 16 :=
    fun I' => (Finset.sum_le_sum fun K _ => rootFixed_sqrtP_le cg hs I' K).trans
      (rootFixed_sum4 cg I')
  have hsum' : ∑ K, Real.sqrt (rootFixed_P cg s K J) ≤ 16 := by
    simp_rw [rootFixed_P_comm cg s _ J]
    exact hsum J
  have h2 : Real.sqrt (2 ^ s) ≤ 2 ^ s := by
    have h1 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hpt : ∀ K, Real.sqrt (rootFixed_P cg s I K) * Real.sqrt (rootFixed_P cg s K J) ≤
      2 ^ s * Real.sqrt (rootFixed_P cg s I J) *
        (Real.sqrt (rootFixed_P cg s I K) + Real.sqrt (rootFixed_P cg s K J)) := by
    intro K
    have hIK := (rootFixed_P_pos cg s I K).le
    have hKJ := (rootFixed_P_pos cg s K J).le
    have hIJ := (rootFixed_P_pos cg s I J).le
    rw [← Real.sqrt_mul hIK]
    calc Real.sqrt (rootFixed_P cg s I K * rootFixed_P cg s K J)
        ≤ Real.sqrt (2 ^ s * rootFixed_P cg s I J *
            (rootFixed_P cg s I K + rootFixed_P cg s K J)) :=
          Real.sqrt_le_sqrt (rootFixed_P_mul cg s I K J)
      _ = Real.sqrt (2 ^ s) * Real.sqrt (rootFixed_P cg s I J) *
            Real.sqrt (rootFixed_P cg s I K + rootFixed_P cg s K J) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ ≤ 2 ^ s * Real.sqrt (rootFixed_P cg s I J) *
            (Real.sqrt (rootFixed_P cg s I K) + Real.sqrt (rootFixed_P cg s K J)) := by
          gcongr
          rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hIK, Real.sq_sqrt hKJ]
          nlinarith [Real.sqrt_nonneg (rootFixed_P cg s I K),
            Real.sqrt_nonneg (rootFixed_P cg s K J)]
  calc _ ≤ ∑ K, 2 ^ s * Real.sqrt (rootFixed_P cg s I J) *
        (Real.sqrt (rootFixed_P cg s I K) + Real.sqrt (rootFixed_P cg s K J)) :=
        Finset.sum_le_sum fun K _ => hpt K
    _ = 2 ^ s * Real.sqrt (rootFixed_P cg s I J) *
          ((∑ K, Real.sqrt (rootFixed_P cg s I K)) + ∑ K, Real.sqrt (rootFixed_P cg s K J)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 ^ s * Real.sqrt (rootFixed_P cg s I J) * (16 + 16) := by
        gcongr
        exact hsum I
    _ = 2 ^ s * 32 * Real.sqrt (rootFixed_P cg s I J) := by ring

/-- At most two labels lie at a given cyclic distance from `i`. -/
theorem rootFixed_fin_fiber (k : ℕ) (i : Fin k) (r : ℕ) :
    (Finset.univ.filter fun j : Fin k => finDist i j = r).card ≤ 2 := by
  classical
  have hval : ∀ a b : Fin k, (a - i).val = (b - i).val → a = b := fun a b h => by
    rw [transferSquares_sub_val, transferSquares_sub_val] at h
    have := a.isLt
    have := b.isLt
    have := i.isLt
    refine Fin.ext ?_
    split_ifs at h <;> omega
  have hval' : ∀ a b : Fin k, (i - a).val = (i - b).val → a = b := fun a b h => by
    rw [transferSquares_sub_val, transferSquares_sub_val] at h
    have := a.isLt
    have := b.isLt
    have := i.isLt
    refine Fin.ext ?_
    split_ifs at h <;> omega
  have h1 : (Finset.univ.filter fun j : Fin k => (j - i).val = r).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter] at ha hb
    exact hval a b (ha.2.trans hb.2.symm)
  have h2 : (Finset.univ.filter fun j : Fin k => (i - j).val = r).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter] at ha hb
    exact hval' a b (ha.2.trans hb.2.symm)
  calc _ ≤ ((Finset.univ.filter fun j : Fin k => (j - i).val = r) ∪
        (Finset.univ.filter fun j : Fin k => (i - j).val = r)).card := by
        refine Finset.card_le_card fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hj ⊢
        rw [finDist] at hj
        rcases min_choice (i - j).val (j - i).val with h | h <;> rw [h] at hj
        · exact Or.inr hj
        · exact Or.inl hj
    _ ≤ _ := (Finset.card_union_le _ _).trans (by omega)

/-- At most `2g + 1` labels lie within cyclic distance `g` of `i`. -/
theorem rootFixed_fin_count (k : ℕ) (i : Fin k) (g : ℕ) :
    (Finset.univ.filter fun j : Fin k => finDist i j ≤ g).card ≤ 2 * g + 2 := by
  classical
  have hmaps : ∀ j ∈ (Finset.univ.filter fun j : Fin k => finDist i j ≤ g),
      finDist i j ∈ Finset.range (g + 1) := fun j hj => by
    simp only [Finset.mem_filter] at hj
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hj.2)
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ r ∈ Finset.range (g + 1), ∑ j ∈ (Finset.univ.filter fun j : Fin k => finDist i j ≤ g)
        with finDist i j = r, 1
      ≤ ∑ r ∈ Finset.range (g + 1), 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← Finset.card_eq_sum_ones]
        refine le_trans (Finset.card_le_card fun j hj => ?_) (rootFixed_fin_fiber k i r)
        simp only [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hj.2⟩
    _ = 2 * g + 2 := by simp; ring

/-- At most `(2g + 2)²` cells lie within grid distance `g` of `I`. -/
theorem rootFixed_cell_count (I : Fin cg.k₁ × Fin cg.k₂) (g : ℕ) :
    (Finset.univ.filter fun J : Fin cg.k₁ × Fin cg.k₂ => cellDist cg I J ≤ g).card ≤
      (2 * g + 2) ^ 2 := by
  classical
  calc _ ≤ ((Finset.univ.filter fun j : Fin cg.k₁ => finDist I.1 j ≤ g) ×ˢ
        (Finset.univ.filter fun j : Fin cg.k₂ => finDist I.2 j ≤ g)).card := by
        refine Finset.card_le_card fun J hJ => ?_
        rw [Finset.mem_filter] at hJ
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        have h := hJ.2
        simp only [cellDist] at h
        exact ⟨⟨Finset.mem_univ _, (le_max_left _ _).trans h⟩,
          ⟨Finset.mem_univ _, (le_max_right _ _).trans h⟩⟩
    _ = _ * _ := Finset.card_product _ _
    _ ≤ (2 * g + 2) * (2 * g + 2) :=
        Nat.mul_le_mul (rootFixed_fin_count _ _ _) (rootFixed_fin_count _ _ _)
    _ = _ := (sq _).symm

/-- `(1 + g)^{-s}` with `g ≤ G` is at least `(1 + G)^{-s}`. -/
theorem rootFixed_P_ge (s : ℕ) (I J : Fin cg.k₁ × Fin cg.k₂) (G : ℝ)
    (hG : (cellDist cg I J : ℝ) ≤ G) : 1 / (1 + G) ^ s ≤ rootFixed_P cg s I J := by
  unfold rootFixed_P
  have : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) s)

/-- `(1 + g)^3 p_e ≤ p_{e−3}`. -/
theorem rootFixed_P_shift (s : ℕ) (I J : Fin cg.k₁ × Fin cg.k₂) :
    (1 + (cellDist cg I J : ℝ)) ^ 3 * rootFixed_P cg (s + 3) I J = rootFixed_P cg s I J := by
  unfold rootFixed_P
  have : (0 : ℝ) < 1 + (cellDist cg I J : ℝ) := by positivity
  rw [pow_add]
  field_simp

end Grid

section Ops

variable {l : ℕ} [NeZero l]

/-- An operator bound may be enlarged. -/
theorem rootFixed_op_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t) (h : t ≤ t')
    (hM : OpNormLe M t) : OpNormLe M t' := fun v =>
  (hM v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The operator bound in the form `‖Mv‖₂ ≤ t‖v‖₂` gives `OpNormLe M t`. -/
theorem rootFixed_op_of_nrm {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : ∀ v, Real.sqrt (l2sq (M *ᵥ v)) ≤ t * Real.sqrt (l2sq v)) : OpNormLe M t := by
  intro v
  have h0 := transferSquares_l2_nonneg (M *ᵥ v)
  have h1 := transferSquares_l2_nonneg v
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h v) 2
  rw [Real.sq_sqrt h0, mul_pow, Real.sq_sqrt h1] at h2
  exact h2

/-- `‖A + B‖ ≤ ‖A‖ + ‖B‖`. -/
theorem rootFixed_op_add {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A + B) (s + t) := by
  refine rootFixed_op_of_nrm fun v => ?_
  have h1 := transferSquares_op_nrm hA hs v
  have h2 := transferSquares_op_nrm hB ht v
  have h3 := transferSquares_nrm_add (A *ᵥ v) (B *ᵥ v)
  rw [← add_mulVec] at h3
  linarith

/-- `‖zA‖ = |z|‖A‖`. -/
theorem rootFixed_op_smul {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hA : OpNormLe A t) (z : ℂ) : OpNormLe (z • A) (‖z‖ * t) := by
  refine rootFixed_op_of_nrm fun v => ?_
  rw [smul_mulVec, transferSquares_nrm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (transferSquares_op_nrm hA ht v) (norm_nonneg _)

/-- The zero matrix has norm `≤ t`. -/
theorem rootFixed_op_zero (t : ℝ) : OpNormLe (0 : Matrix (Site l) (Site l) ℂ) t :=
  fun v => by
    simp only [zero_mulVec, Pi.zero_apply, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The bilinear form of a matrix of norm `≤ t`: `|∑ u_a M_ab g_b| ≤ t‖u‖₂‖g‖₂`. -/
theorem rootFixed_pair {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) (hM : OpNormLe M t)
    (u g : Site l → ℂ) :
    ‖∑ a, ∑ b, u a * M a b * g b‖ ≤ t * Real.sqrt (l2sq u) * Real.sqrt (l2sq g) := by
  have e : ∑ a, ∑ b, u a * M a b * g b = star (star u) ⬝ᵥ (M *ᵥ g) := by
    simp only [star_star, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e]
  refine (transferSquares_cs (star u) (M *ᵥ g)).trans ?_
  rw [transferSquares_l2_star]
  calc Real.sqrt (l2sq u) * Real.sqrt (l2sq (M *ᵥ g))
      ≤ Real.sqrt (l2sq u) * (t * Real.sqrt (l2sq g)) :=
        mul_le_mul_of_nonneg_left (transferSquares_op_nrm hM ht g) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- A block `P_UMP_V` with entries bounded by `K ≥ 0` satisfying the weighted Schur conditions
with positive weights `w` has norm `≤ t`. -/
theorem rootFixed_wschur (U V : Finset (Site l)) (M : Matrix (Site l) (Site l) ℂ)
    (K : Site l → Site l → ℝ) (w : Site l → ℝ) (t : ℝ) (hw : ∀ a, 0 < w a) (ht : 0 ≤ t)
    (hK : ∀ x z, ‖M x z‖ ≤ K x z)
    (hrow : ∀ x ∈ U, ∑ z ∈ V, K x z * w z ≤ t * w x)
    (hcol : ∀ z ∈ V, ∑ x ∈ U, K x z * w x ≤ t * w z) :
    OpNormLe (projOn U * M * projOn V) t := by
  refine transferSquares_op_of_pair _ t ht fun u g => ?_
  rw [transferSquares_block_sum]
  have hK0 : ∀ x z, 0 ≤ K x z := fun x z => (norm_nonneg _).trans (hK x z)
  set S := ∑ x ∈ U, ∑ z ∈ V, K x z * (‖u x‖ * ‖g z‖) with hS
  have h1 : ‖∑ a, ∑ b, M a b * ((projOn U *ᵥ u) a * (projOn V *ᵥ g) b)‖ ≤ S := by
    refine (norm_sum_le _ _).trans ?_
    rw [hS, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
    have e0 : ∑ a ∈ Finset.univ.filter (fun a => a ∉ U),
        ‖∑ b, M a b * ((projOn U *ᵥ u) a * (projOn V *ᵥ g) b)‖ = 0 :=
      Finset.sum_eq_zero fun a ha => by
        rw [Finset.mem_filter] at ha
        simp [transferSquares_proj_apply, ha.2]
    rw [e0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_le_sum fun a ha => (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V)]
    have e1 : ∑ b ∈ Finset.univ.filter (fun b => b ∉ V),
        ‖M a b * ((projOn U *ᵥ u) a * (projOn V *ᵥ g) b)‖ = 0 :=
      Finset.sum_eq_zero fun b hb => by
        rw [Finset.mem_filter] at hb
        simp [transferSquares_proj_apply, hb.2]
    rw [e1, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [transferSquares_proj_apply, transferSquares_proj_apply]
    simp only [ha, hb, ite_true, norm_mul]
    exact mul_le_mul_of_nonneg_right (hK a b) (by positivity)
  have hU : ∑ x ∈ U, ‖u x‖ ^ 2 ≤ l2sq u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hV : ∑ z ∈ V, ‖g z‖ ^ 2 ≤ l2sq g :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hA : ∑ p ∈ U ×ˢ V, K p.1 p.2 * w p.2 / w p.1 * ‖u p.1‖ ^ 2 ≤ t * l2sq u := by
    rw [Finset.sum_product]
    calc ∑ x ∈ U, ∑ z ∈ V, K x z * w z / w x * ‖u x‖ ^ 2
        = ∑ x ∈ U, (∑ z ∈ V, K x z * w z) / w x * ‖u x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_div, Finset.sum_mul]
      _ ≤ ∑ x ∈ U, t * ‖u x‖ ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [div_le_iff₀ (hw x)]
          exact hrow x hx
      _ ≤ t * l2sq u := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hU ht
  have hB : ∑ p ∈ U ×ˢ V, K p.1 p.2 * w p.1 / w p.2 * ‖g p.2‖ ^ 2 ≤ t * l2sq g := by
    rw [Finset.sum_product, Finset.sum_comm]
    calc ∑ z ∈ V, ∑ x ∈ U, K x z * w x / w z * ‖g z‖ ^ 2
        = ∑ z ∈ V, (∑ x ∈ U, K x z * w x) / w z * ‖g z‖ ^ 2 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_div, Finset.sum_mul]
      _ ≤ ∑ z ∈ V, t * ‖g z‖ ^ 2 := by
          refine Finset.sum_le_sum fun z hz => ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [div_le_iff₀ (hw z)]
          exact hcol z hz
      _ ≤ t * l2sq g := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hV ht
  have hCS : S ^ 2 ≤ (t * l2sq u) * (t * l2sq g) := by
    have hS' : S = ∑ p ∈ U ×ˢ V, K p.1 p.2 * (‖u p.1‖ * ‖g p.2‖) := by
      rw [hS, Finset.sum_product]
    rw [hS']
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => ?_) (fun p _ => ?_)
      (fun p _ => ?_)).trans (mul_le_mul hA hB ?_ ?_)
    · have := hw p.1
      have := hw p.2
      have := hK0 p.1 p.2
      positivity
    · have := hw p.1
      have := hw p.2
      have := hK0 p.1 p.2
      positivity
    · have h1 := hw p.1
      have h2 := hw p.2
      have h3 := hK0 p.1 p.2
      rw [le_iff_eq_or_lt]
      left
      field_simp
    · exact Finset.sum_nonneg fun p _ => by
        have := hw p.1
        have := hw p.2
        have := hK0 p.1 p.2
        positivity
    · exact mul_nonneg ht (transferSquares_l2_nonneg _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
    mul_nonneg (hK0 x z) (by positivity)
  have hfin : S ≤ t * Real.sqrt (l2sq u) * Real.sqrt (l2sq g) := by
    have hr : 0 ≤ t * Real.sqrt (l2sq u) * Real.sqrt (l2sq g) := by positivity
    refine abs_le_of_sq_le_sq' ?_ hr |>.2
    calc S ^ 2 ≤ (t * l2sq u) * (t * l2sq g) := hCS
      _ = (t * Real.sqrt (l2sq u) * Real.sqrt (l2sq g)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (transferSquares_l2_nonneg _),
            Real.sq_sqrt (transferSquares_l2_nonneg _)]
          ring
  exact h1.trans hfin

end Ops

section Cells

variable {l : ℕ} [NeZero l] (cg : CellGrid l)

/-- `(1_K v)_a = 1[cell a = K] v_a`. -/
theorem rootFixed_proj_cell (K : Fin cg.k₁ × Fin cg.k₂) (v : Site l → ℂ) (a : Site l) :
    (projOn (Probe.cellSet cg K) *ᵥ v) a = if cg.cell a = K then v a else 0 := by
  rw [transferSquares_proj_apply]
  simp [Probe.cellSet]

/-- The cells partition the sites: `∑_K 1_K v = v`. -/
theorem rootFixed_cells_sum (v : Site l → ℂ) :
    ∑ K, projOn (Probe.cellSet cg K) *ᵥ v = v := by
  funext a
  rw [Finset.sum_apply]
  simp only [rootFixed_proj_cell]
  rw [Finset.sum_ite_eq]
  simp

/-- `‖v‖₂² = ∑_K ‖1_K v‖₂²`. -/
theorem rootFixed_l2_cells (v : Site l → ℂ) :
    l2sq v = ∑ K, l2sq (projOn (Probe.cellSet cg K) *ᵥ v) := by
  simp only [l2sq, rootFixed_proj_cell]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : ∀ K : Fin cg.k₁ × Fin cg.k₂, ‖(if cg.cell a = K then v a else 0)‖ ^ 2 =
      if cg.cell a = K then ‖v a‖ ^ 2 else 0 := fun K => by split_ifs <;> simp
  simp only [e]
  rw [Finset.sum_ite_eq]
  simp

/-- `‖1_K v‖₂² = ∑_{a ∈ K} |v_a|²`. -/
theorem rootFixed_l2_proj (K : Fin cg.k₁ × Fin cg.k₂) (v : Site l → ℂ) :
    l2sq (projOn (Probe.cellSet cg K) *ᵥ v) = ∑ a ∈ Probe.cellSet cg K, ‖v a‖ ^ 2 := by
  simp only [l2sq, transferSquares_proj_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Probe.cellSet cg K)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun a => a ∉ Probe.cellSet cg K)
    (fun a ha => by rw [Finset.mem_filter] at ha; simp [ha.2]), add_zero,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun a ha => by simp [ha]

/-- `1_K 1_K v = 1_K v`. -/
theorem rootFixed_proj_idem (U : Finset (Site l)) (v : Site l → ℂ) :
    projOn U *ᵥ (projOn U *ᵥ v) = projOn U *ᵥ v := by
  funext a
  simp only [transferSquares_proj_apply]
  split_ifs <;> rfl

/-- The block test of a matrix `M`: `1_J (Mv) = ∑_K (P_J M P_K) v`. -/
theorem rootFixed_block_decomp (M : Matrix (Site l) (Site l) ℂ) (J : Fin cg.k₁ × Fin cg.k₂)
    (v : Site l → ℂ) :
    projOn (Probe.cellSet cg J) *ᵥ (M *ᵥ v) =
      ∑ K, (projOn (Probe.cellSet cg J) * M * projOn (Probe.cellSet cg K)) *ᵥ
        (projOn (Probe.cellSet cg K) *ᵥ v) := by
  conv_lhs => rw [← rootFixed_cells_sum cg v, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, rootFixed_proj_idem]

/-- The block Schur test: blocks `‖P_J M P_K‖ ≤ t_JK` with row and column sums of `t` at most
`T` give `‖M‖ ≤ T`. -/
theorem rootFixed_block_schur (M : Matrix (Site l) (Site l) ℂ)
    (t : Fin cg.k₁ × Fin cg.k₂ → Fin cg.k₁ × Fin cg.k₂ → ℝ) (T : ℝ) (ht : ∀ J K, 0 ≤ t J K)
    (hM : ∀ J K, OpNormLe (projOn (Probe.cellSet cg J) * M * projOn (Probe.cellSet cg K))
      (t J K))
    (hrow : ∀ J, ∑ K, t J K ≤ T) (hcol : ∀ K, ∑ J, t J K ≤ T) : OpNormLe M T := by
  have hT : 0 ≤ T := le_trans (Finset.sum_nonneg fun K _ => ht _ K) (hrow (cg.cell 0))
  intro v
  set n : Fin cg.k₁ × Fin cg.k₂ → ℝ := fun K => Real.sqrt (l2sq (projOn (Probe.cellSet cg K) *ᵥ v))
    with hn
  have hn0 : ∀ K, 0 ≤ n K := fun K => Real.sqrt_nonneg _
  have hJ : ∀ J, Real.sqrt (l2sq (projOn (Probe.cellSet cg J) *ᵥ (M *ᵥ v))) ≤ ∑ K, t J K * n K :=
    fun J => by
      rw [rootFixed_block_decomp]
      refine (transferSquares_nrm_sum _ _).trans (Finset.sum_le_sum fun K _ => ?_)
      exact transferSquares_op_nrm (hM J K) (ht J K) _
  have hJ2 : ∀ J, l2sq (projOn (Probe.cellSet cg J) *ᵥ (M *ᵥ v)) ≤
      T * ∑ K, t J K * n K ^ 2 := fun J => by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hJ J) 2
    rw [Real.sq_sqrt (transferSquares_l2_nonneg _)] at h1
    refine h1.trans ?_
    have h2 : (∑ K, t J K * n K) ^ 2 ≤ (∑ K, t J K) * ∑ K, t J K * n K ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun K _ => ht J K)
        (fun K _ => mul_nonneg (ht J K) (sq_nonneg _)) (fun K _ => by
          rw [mul_pow, sq (t J K), mul_assoc])
    exact h2.trans (mul_le_mul_of_nonneg_right (hrow J)
      (Finset.sum_nonneg fun K _ => mul_nonneg (ht J K) (sq_nonneg _)))
  have hsum : ∑ K, n K ^ 2 = l2sq v := by
    rw [rootFixed_l2_cells cg v]
    exact Finset.sum_congr rfl fun K _ => Real.sq_sqrt (transferSquares_l2_nonneg _)
  change l2sq (M *ᵥ v) ≤ T ^ 2 * l2sq v
  rw [rootFixed_l2_cells cg (M *ᵥ v)]
  calc ∑ J, l2sq (projOn (Probe.cellSet cg J) *ᵥ (M *ᵥ v))
      ≤ ∑ J, T * ∑ K, t J K * n K ^ 2 := Finset.sum_le_sum fun J _ => hJ2 J
    _ = T * ∑ K, (∑ J, t J K) * n K ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ T * ∑ K, T * n K ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_right (hcol K) (sq_nonneg _)) hT
    _ = T ^ 2 * l2sq v := by rw [← Finset.mul_sum, hsum]; ring

end Cells

section Mixed

variable {l : ℕ} [NeZero l]

/-- One entry against the `4/3,c` norm: `c_b|v_b|⁴ ≤ ‖v‖⁴_{4/3,c}`. -/
theorem rootFixed_w43_entry (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (v : Site l → ℂ) (b : Site l) :
    c b * ‖v b‖ ^ 4 ≤ wNorm (4 / 3) c v ^ 4 := by
  set S := ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖v a‖ ^ (4 / 3 : ℝ) with hS
  have ht : ∀ a, 0 ≤ c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖v a‖ ^ (4 / 3 : ℝ) := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => ht a
  have e : wNorm (4 / 3) c v ^ 4 = S ^ (3 : ℝ) := by
    unfold wNorm
    rw [← hS, ← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  have hb : c b ^ (1 - (4 / 3 : ℝ) / 2) * ‖v b‖ ^ (4 / 3 : ℝ) ≤ S :=
    Finset.single_le_sum (f := fun a => c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖v a‖ ^ (4 / 3 : ℝ))
      (fun a _ => ht a) (Finset.mem_univ b)
  have e2 : (c b ^ (1 - (4 / 3 : ℝ) / 2) * ‖v b‖ ^ (4 / 3 : ℝ)) ^ (3 : ℝ) = c b * ‖v b‖ ^ 4 := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hc b).le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (hc b).le, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [e, ← e2]
  exact Real.rpow_le_rpow (ht b) hb (by norm_num)

/-- A crude mixed bound: entries `|M_ab| ≤ η` and `c₋ ≤ c_a`, `c₋ ≤ 1`, give
`‖Mv‖_{4,c} ≤ N²η/c₋² ‖v‖_{4/3,c}`, `N` the number of sites. -/
theorem rootFixed_crude_mixed (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (cm : ℝ) (hcm : 0 < cm)
    (hcm1 : cm ≤ 1) (hcl : ∀ a, cm ≤ c a) (M : Matrix (Site l) (Site l) ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hM : ∀ a b, ‖M a b‖ ≤ η) (v : Site l → ℂ) :
    wNorm 4 c (M *ᵥ v) ≤ (Fintype.card (Site l) : ℝ) ^ 2 * η / cm ^ 2 * wNorm (4 / 3) c v := by
  set W := wNorm (4 / 3) c v with hW
  set N : ℝ := (Fintype.card (Site l) : ℝ) with hN
  have hW0 : 0 ≤ W := transferSquares_wp_nonneg _ c hc v
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hv : ∀ b, ‖v b‖ ≤ W / cm := fun b => by
    have h1 := rootFixed_w43_entry c hc v b
    have h2 : cm ^ 4 * ‖v b‖ ^ 4 ≤ W ^ 4 := by
      have : cm ^ 4 ≤ c b := by
        calc cm ^ 4 ≤ cm := pow_le_of_le_one hcm.le hcm1 (by norm_num)
          _ ≤ c b := hcl b
      nlinarith [pow_nonneg (norm_nonneg (v b)) 4]
    rw [le_div_iff₀ hcm, mul_comm]
    rw [← mul_pow] at h2
    exact (pow_le_pow_iff_left₀ (by positivity) hW0 (by norm_num)).1 h2
  have hMv : ∀ a, ‖(M *ᵥ v) a‖ ≤ N * η * (W / cm) := fun a => by
    calc ‖(M *ᵥ v) a‖ ≤ ∑ b, ‖M a b‖ * ‖v b‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp only [norm_mul]
      _ ≤ ∑ _b : Site l, η * (W / cm) := Finset.sum_le_sum fun b _ =>
          mul_le_mul (hM a b) (hv b) (norm_nonneg _) hη
      _ = N * η * (W / cm) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hN]
          ring
  have hX0 : 0 ≤ N * η * (W / cm) := by positivity
  have h4 : wNorm 4 c (M *ᵥ v) ^ 4 ≤ ((N ^ 2 * η / cm ^ 2) * W) ^ 4 := by
    rw [transferSquares_w4_pow c hc]
    calc ∑ a, ‖(M *ᵥ v) a‖ ^ 4 / c a ≤ ∑ _a : Site l, (N * η * (W / cm)) ^ 4 / cm :=
          Finset.sum_le_sum fun a _ => div_le_div₀ (by positivity)
            (pow_le_pow_left₀ (norm_nonneg _) (hMv a) 4) hcm (hcl a)
      _ = N * ((N * η * (W / cm)) ^ 4 / cm) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ ((N ^ 2 * η / cm ^ 2) * W) ^ 4 := by
          have e : ((N ^ 2 * η / cm ^ 2) * W) ^ 4 =
              (N ^ 3 / cm ^ 3) * (N * ((N * η * (W / cm)) ^ 4 / cm)) := by
            field_simp
          rw [e]
          refine le_mul_of_one_le_left (by positivity) ?_
          rw [le_div_iff₀ (by positivity), one_mul]
          calc cm ^ 3 ≤ 1 := pow_le_one₀ hcm.le hcm1
            _ ≤ N ^ 3 := one_le_pow₀ hN1
  exact (pow_le_pow_iff_left₀ (transferSquares_w4_nonneg c hc _) (by positivity)
    (by norm_num)).1 h4

/-- The multiplier `1_K F_d` on `1_K u`: `‖1_K(du/√c)‖_{4/3,c} ≤ r‖1_K u‖_{4,c}` when
`‖1_K d‖₂ ≤ r`. -/
theorem rootFixed_mul_cell (cg : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (dd u : Site l → ℂ) (r : ℝ) (hr : 0 ≤ r) (hdd : LocLe cg dd r)
    (K : Fin cg.k₁ × Fin cg.k₂) :
    wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ
        fun a => dd a * u a / ((Real.sqrt (c a) : ℝ) : ℂ)) ≤
      r * wNorm 4 c (projOn (Probe.cellSet cg K) *ᵥ u) := by
  have e : (projOn (Probe.cellSet cg K) *ᵥ fun a => dd a * u a / ((Real.sqrt (c a) : ℝ) : ℂ)) =
      fun a => (projOn (Probe.cellSet cg K) *ᵥ dd) a * (projOn (Probe.cellSet cg K) *ᵥ u) a /
        ((Real.sqrt (c a) : ℝ) : ℂ) := by
    funext a
    simp only [transferSquares_proj_apply]
    split_ifs <;> simp
  rw [e]
  refine (transferSquares_mulw c hc _ _).trans (mul_le_mul_of_nonneg_right ?_
    (transferSquares_w4_nonneg c hc _))
  rw [rootFixed_l2_proj, ← Real.sqrt_sq hr]
  exact Real.sqrt_le_sqrt (hdd K)

/-- The a priori bound behind (10.18): if `u = u⁰ + C^b F_d u` with
`‖1_I C^b 1_K‖_{4/3,c→4,c} ≤ L p_IK`, `‖d‖_loc ≤ r`, `‖1_I u⁰‖_{4,c} ≤ Bπ_I`,
`∑_K p_IK π_K ≤ Z π_I` and `LrZ ≤ 1/2`, then `‖1_I u‖_{4,c} ≤ 2Bπ_I`. -/
theorem rootFixed_apriori (cg : CellGrid l) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (Cb : Matrix (Site l) (Site l) ℂ) (e : ℕ) (L r Zc B : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 c (projOn (Probe.cellSet cg I) *ᵥ (Cb *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) c w)
    (dd : Site l → ℂ) (hdd : LocLe cg dd r) (π : Fin cg.k₁ × Fin cg.k₂ → ℝ)
    (hπ : ∀ I, 0 < π I) (hconv : ∀ I, ∑ K, rootFixed_P cg e I K * π K ≤ Zc * π I)
    (hsmall : L * r * Zc ≤ 1 / 2) (u u0 : Site l → ℂ)
    (hu0 : ∀ I, wNorm 4 c (projOn (Probe.cellSet cg I) *ᵥ u0) ≤ B * π I)
    (heq : u = u0 + Cb *ᵥ fun a => dd a * u a / ((Real.sqrt (c a) : ℝ) : ℂ))
    (I : Fin cg.k₁ × Fin cg.k₂) :
    wNorm 4 c (projOn (Probe.cellSet cg I) *ᵥ u) ≤ 2 * B * π I := by
  set Fu : Site l → ℂ := fun a => dd a * u a / ((Real.sqrt (c a) : ℝ) : ℂ) with hFu
  set n : Fin cg.k₁ × Fin cg.k₂ → ℝ := fun K => wNorm 4 c (projOn (Probe.cellSet cg K) *ᵥ u)
    with hn
  have hn0 : ∀ K, 0 ≤ n K := fun K => transferSquares_w4_nonneg c hc _
  have hstep : ∀ J, n J ≤ B * π J + L * r * ∑ K, rootFixed_P cg e J K * n K := fun J => by
    have e1 : projOn (Probe.cellSet cg J) *ᵥ u = projOn (Probe.cellSet cg J) *ᵥ u0 +
        ∑ K, projOn (Probe.cellSet cg J) *ᵥ (Cb *ᵥ (projOn (Probe.cellSet cg K) *ᵥ Fu)) := by
      conv_lhs => rw [heq]
      rw [mulVec_add, ← mulVec_sum, ← mulVec_sum, rootFixed_cells_sum]
    change wNorm 4 c (projOn (Probe.cellSet cg J) *ᵥ u) ≤ _
    rw [e1]
    refine (transferSquares_w4_add c hc _ _).trans (add_le_add (hu0 J) ?_)
    refine (transferSquares_w4_sum c hc _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun K _ => ?_
    have hsupp : ∀ a ∉ Probe.cellSet cg K, (projOn (Probe.cellSet cg K) *ᵥ Fu) a = 0 :=
      fun a ha => by simp [transferSquares_proj_apply, ha]
    refine (hCb J K _ hsupp).trans ?_
    have h2 := rootFixed_mul_cell cg c hc dd u r hr hdd K
    have hP := (rootFixed_P_pos cg e J K).le
    calc L * rootFixed_P cg e J K * wNorm (4 / 3) c (projOn (Probe.cellSet cg K) *ᵥ Fu)
        ≤ L * rootFixed_P cg e J K * (r * n K) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = L * r * (rootFixed_P cg e J K * n K) := by ring
  have : Nonempty (Fin cg.k₁ × Fin cg.k₂) := ⟨cg.cell 0⟩
  obtain ⟨I₀, hI₀⟩ := Finite.exists_max fun K => n K / π K
  set t := n I₀ / π I₀ with ht
  have ht0 : 0 ≤ t := div_nonneg (hn0 _) (hπ _).le
  have hnK : ∀ K, n K ≤ t * π K := fun K => by
    have := hI₀ K
    rwa [div_le_iff₀ (hπ K)] at this
  have hbound : ∀ J, n J ≤ (B + t / 2) * π J := fun J => by
    have h1 : ∑ K, rootFixed_P cg e J K * n K ≤ t * (Zc * π J) := by
      calc ∑ K, rootFixed_P cg e J K * n K ≤ ∑ K, rootFixed_P cg e J K * (t * π K) :=
            Finset.sum_le_sum fun K _ => mul_le_mul_of_nonneg_left (hnK K)
              (rootFixed_P_pos cg e J K).le
        _ = t * ∑ K, rootFixed_P cg e J K * π K := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun K _ => by ring
        _ ≤ t * (Zc * π J) := mul_le_mul_of_nonneg_left (hconv J) ht0
    have hLr : 0 ≤ L * r := mul_nonneg hL hr
    have h2 : L * r * ∑ K, rootFixed_P cg e J K * n K ≤ t / 2 * π J := by
      calc L * r * ∑ K, rootFixed_P cg e J K * n K ≤ L * r * (t * (Zc * π J)) :=
            mul_le_mul_of_nonneg_left h1 hLr
        _ = (L * r * Zc) * t * π J := by ring
        _ ≤ 1 / 2 * t * π J := by
            have := (hπ J).le
            gcongr
        _ = t / 2 * π J := by ring
    have := hstep J
    nlinarith
  have htB : t ≤ 2 * B := by
    have h1 := hbound I₀
    have h2 : t * π I₀ = n I₀ := by rw [ht, div_mul_cancel₀ _ (hπ I₀).ne']
    have h3 : t * π I₀ ≤ (B + t / 2) * π I₀ := h2 ▸ h1
    have h4 := le_of_mul_le_mul_right h3 (hπ I₀)
    linarith
  have := hbound I
  have hπI := (hπ I).le
  calc n I ≤ (B + t / 2) * π I := this
    _ ≤ (2 * B) * π I := mul_le_mul_of_nonneg_right (by linarith) hπI
    _ = 2 * B * π I := rfl

/-- The weighted Hilbert–Schmidt form `∑_{x,z} |f_x||X_xz|²|g_z|/(a_xa_z)`, `a = √c`, of the
proof of (10.19). -/
def rootFixed_hs (c : Site l → ℝ) (f : Site l → ℂ) (X : Matrix (Site l) (Site l) ℂ)
    (g : Site l → ℂ) : ℝ :=
  ∑ x, ∑ z, ‖f x‖ * ‖X x z‖ ^ 2 * ‖g z‖ / (Real.sqrt (c x) * Real.sqrt (c z))

/-- The weight `√(|f_x||g_z|/(a_xa_z))` of the Hilbert–Schmidt form. -/
def rootFixed_hsw (c : Site l → ℝ) (f g : Site l → ℂ) (p : Site l × Site l) : ℝ :=
  Real.sqrt (‖f p.1‖ * ‖g p.2‖ / (Real.sqrt (c p.1) * Real.sqrt (c p.2)))

/-- The Hilbert–Schmidt form as a squared Euclidean norm. -/
theorem rootFixed_hs_eq (c : Site l → ℝ) (f : Site l → ℂ) (X : Matrix (Site l) (Site l) ℂ)
    (g : Site l → ℂ) :
    rootFixed_hs c f X g = ‖(WithLp.toLp 2 (fun p : Site l × Site l =>
      ((rootFixed_hsw c f g p : ℝ) : ℂ) * X p.1 p.2) :
        EuclideanSpace ℂ (Site l × Site l))‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  change _ = ∑ p : Site l × Site l, ‖((rootFixed_hsw c f g p : ℝ) : ℂ) * X p.1 p.2‖ ^ 2
  rw [Fintype.sum_prod_type]
  unfold rootFixed_hs
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  have h0 : (0 : ℝ) ≤ rootFixed_hsw c f g (x, z) := Real.sqrt_nonneg _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, mul_pow, rootFixed_hsw,
    Real.sq_sqrt (by positivity)]
  ring

/-- `√` of the Hilbert–Schmidt form is subadditive over finite sums (Minkowski). -/
theorem rootFixed_hs_sum {ι : Type*} (s : Finset ι) (c : Site l → ℝ) (f g : Site l → ℂ)
    (X : ι → Matrix (Site l) (Site l) ℂ) :
    Real.sqrt (rootFixed_hs c f (∑ i ∈ s, X i) g) ≤
      ∑ i ∈ s, Real.sqrt (rootFixed_hs c f (X i) g) := by
  simp only [rootFixed_hs_eq, Real.sqrt_sq (norm_nonneg _)]
  have e : (WithLp.toLp 2 (fun p : Site l × Site l => ((rootFixed_hsw c f g p : ℝ) : ℂ) *
      (∑ i ∈ s, X i) p.1 p.2) : EuclideanSpace ℂ (Site l × Site l)) =
      ∑ i ∈ s, (WithLp.toLp 2 (fun p : Site l × Site l => ((rootFixed_hsw c f g p : ℝ) : ℂ) *
        X i p.1 p.2) : EuclideanSpace ℂ (Site l × Site l)) := by
    rw [← WithLp.toLp_sum]
    congr 1
    funext p
    simp only [Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum]
  rw [e]
  exact norm_sum_le _ _

/-- `√` of the Hilbert–Schmidt form is subadditive. -/
theorem rootFixed_hs_add (c : Site l → ℝ) (f g : Site l → ℂ) (X Y : Matrix (Site l) (Site l) ℂ) :
    Real.sqrt (rootFixed_hs c f (X + Y) g) ≤
      Real.sqrt (rootFixed_hs c f X g) + Real.sqrt (rootFixed_hs c f Y g) := by
  have := rootFixed_hs_sum (Finset.univ : Finset (Fin 2)) c f g
    (![X, Y] : Fin 2 → Matrix (Site l) (Site l) ℂ)
  simpa [Fin.sum_univ_two] using this

/-- The Hilbert–Schmidt form depends only on the moduli of the entries. -/
theorem rootFixed_hs_congr (c : Site l → ℝ) (f g : Site l → ℂ) (X Y : Matrix (Site l) (Site l) ℂ)
    (h : ∀ x z, ‖X x z‖ = ‖Y x z‖) : rootFixed_hs c f X g = rootFixed_hs c f Y g := by
  unfold rootFixed_hs
  simp_rw [h]

/-- Cauchy–Schwarz for two Hilbert–Schmidt forms:
`∑ |f_x||g_z||X_xz||Y_xz|/(a_xa_z) ≤ √hs(X)√hs(Y)`. -/
theorem rootFixed_hs_pair (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (f g : Site l → ℂ)
    (X Y : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, ‖f x‖ * ‖g z‖ * ‖X x z‖ * ‖Y x z‖ / (Real.sqrt (c x) * Real.sqrt (c z)) ≤
      Real.sqrt (rootFixed_hs c f X g) * Real.sqrt (rootFixed_hs c f Y g) := by
  have hs : ∀ a, 0 < Real.sqrt (c a) := fun a => Real.sqrt_pos.2 (hc a)
  have e1 : ∀ (Z : Matrix (Site l) (Site l) ℂ), rootFixed_hs c f Z g =
      ∑ p : Site l × Site l, (rootFixed_hsw c f g p * ‖Z p.1 p.2‖) ^ 2 := fun Z => by
    rw [Fintype.sum_prod_type]
    unfold rootFixed_hs
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [mul_pow, rootFixed_hsw, Real.sq_sqrt (by positivity)]
    ring
  have e2 : ∑ x, ∑ z, ‖f x‖ * ‖g z‖ * ‖X x z‖ * ‖Y x z‖ / (Real.sqrt (c x) * Real.sqrt (c z)) =
      ∑ p : Site l × Site l, (rootFixed_hsw c f g p * ‖X p.1 p.2‖) *
        (rootFixed_hsw c f g p * ‖Y p.1 p.2‖) := by
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    have hw : rootFixed_hsw c f g (x, z) * rootFixed_hsw c f g (x, z) =
        ‖f x‖ * ‖g z‖ / (Real.sqrt (c x) * Real.sqrt (c z)) :=
      Real.mul_self_sqrt (by have := hs x; have := hs z; positivity)
    rw [show rootFixed_hsw c f g (x, z) * ‖X (x, z).1 (x, z).2‖ *
        (rootFixed_hsw c f g (x, z) * ‖Y (x, z).1 (x, z).2‖) =
        (rootFixed_hsw c f g (x, z) * rootFixed_hsw c f g (x, z)) * (‖X x z‖ * ‖Y x z‖) by ring,
      hw]
    ring
  rw [e2, e1, e1]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The form at a scaled matrix `C^b = RG^bR`: `hs(f, C^b, g) = 𝔪 ∑ |f_x| β|G^b_xz|² |g_z|`. -/
theorem rootFixed_hs_C (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (Gb : Matrix (Site l) (Site l) ℂ) (f g : Site l → ℂ) :
    rootFixed_hs d.mass f (Rmat d * Gb * Rmat d) g =
      d.m * ∑ x, ∑ z, ‖f x‖ * (d.β * ‖Gb x z‖ ^ 2) * ‖g z‖ := by
  unfold rootFixed_hs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hh : 0 < d.h := div_pos hβ hm
  have hyx := hy x
  have hyz := hy z
  have ex : Real.sqrt (d.mass x) = Real.sqrt d.h * d.y x := by
    rw [RespData.mass, Real.sqrt_mul hh.le, Real.sqrt_sq hyx.le]
  have ez : Real.sqrt (d.mass z) = Real.sqrt d.h * d.y z := by
    rw [RespData.mass, Real.sqrt_mul hh.le, Real.sqrt_sq hyz.le]
  have hentry : ‖(Rmat d * Gb * Rmat d) x z‖ ^ 2 = d.β * d.y x * (d.β * d.y z) * ‖Gb x z‖ ^ 2 := by
    simp only [Rmat, diagonal_mul, mul_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (mul_pos hβ hyx).le, Real.sq_sqrt (mul_pos hβ hyz).le]
    ring
  rw [hentry, ex, ez]
  have hsh : Real.sqrt d.h ^ 2 = d.β / d.m := by rw [Real.sq_sqrt hh.le]; rfl
  have hsh0 : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  field_simp
  rw [hsh]
  field_simp

/-- The Hilbert–Schmidt estimate of a product `C^b (1_K F_d) A` behind (10.19):
for symmetric `A` with `‖1_J A 1_K‖_{4/3,c→4,c} ≤ τ` and `g` supported in `J`,
`hs(f, C^b 1_K F_d A, g) ≤ τ²‖d‖₂‖g‖₂ hs(f, C^b, d)` for `d` supported in `K`. -/
theorem rootFixed_hs_prod (c : Site l → ℝ) (hc : ∀ a, 0 < c a) (Cb A : Matrix (Site l) (Site l) ℂ)
    (hA : Aᵀ = A) (K J : Finset (Site l)) (dd : Site l → ℂ) (hdd : ∀ a ∉ K, dd a = 0) (τ : ℝ)
    (hAm : ∀ v : Site l → ℂ, (∀ a ∉ K, v a = 0) →
      wNorm 4 c (projOn J *ᵥ (A *ᵥ v)) ≤ τ * wNorm (4 / 3) c v)
    (f g : Site l → ℂ) (hg : ∀ a ∉ J, g a = 0) :
    rootFixed_hs c f (Cb * diagonal (fun a => dd a / ((Real.sqrt (c a) : ℝ) : ℂ)) * A) g ≤
      τ ^ 2 * Real.sqrt (l2sq dd) * Real.sqrt (l2sq g) * rootFixed_hs c f Cb dd := by
  have hs : ∀ a, 0 < Real.sqrt (c a) := fun a => Real.sqrt_pos.2 (hc a)
  set v : Site l → Site l → ℂ := fun x w => Cb x w * (dd w / ((Real.sqrt (c w) : ℝ) : ℂ)) with hv
  have hvK : ∀ x, ∀ a ∉ K, v x a = 0 := fun x a ha => by simp [hv, hdd a ha]
  have hentry : ∀ x z, (Cb * diagonal (fun a => dd a / ((Real.sqrt (c a) : ℝ) : ℂ)) * A) x z =
      (A *ᵥ v x) z := fun x z => by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, mulVec, dotProduct, hv]
    refine Finset.sum_congr rfl fun w _ => ?_
    have := congrFun (congrFun hA w) z
    rw [transpose_apply] at this
    rw [← this]
    ring
  -- the inner sum at a fixed row
  have hinner : ∀ x, ∑ z, ‖(A *ᵥ v x) z‖ ^ 2 * ‖g z‖ / Real.sqrt (c z) ≤
      τ ^ 2 * Real.sqrt (l2sq dd) * Real.sqrt (l2sq g) *
        ∑ w, ‖Cb x w‖ ^ 2 * ‖dd w‖ / Real.sqrt (c w) := fun x => by
    set Y := projOn J *ᵥ (A *ᵥ v x) with hY
    have e1 : ∑ z, ‖(A *ᵥ v x) z‖ ^ 2 * ‖g z‖ / Real.sqrt (c z) =
        ∑ z, ‖g z‖ * ‖Y z‖ * ‖Y z‖ / Real.sqrt (c z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hY, transferSquares_proj_apply]
      by_cases hz : z ∈ J
      · simp only [hz, ite_true]; ring
      · simp [hz, hg z hz]
    rw [e1]
    refine (transferSquares_cs3 c hc g Y Y).trans ?_
    have hYb := hAm (v x) (hvK x)
    have hY0 := transferSquares_w4_nonneg c hc Y
    -- the `4/3` norm of the row
    set u : Site l → ℂ := fun w => ((‖Cb x w‖ * Real.sqrt (‖dd w‖ / Real.sqrt (c w)) : ℝ) : ℂ)
      with hu
    set X : Site l → ℂ := fun w => ((Real.sqrt (‖dd w‖ * Real.sqrt (c w)) : ℝ) : ℂ) with hX
    have hvw : wNorm (4 / 3) c (v x) =
        wNorm (4 / 3) c (fun w => u w * X w / ((Real.sqrt (c w) : ℝ) : ℂ)) := by
      refine transferSquares_wp_congr _ c _ _ fun w => ?_
      simp only [hv, hu, hX, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.sqrt_mul (by positivity)]
      have : ‖dd w‖ / Real.sqrt (c w) * (‖dd w‖ * Real.sqrt (c w)) = ‖dd w‖ ^ 2 := by
        have := (hs w).ne'
        field_simp
      rw [this, Real.sqrt_sq (norm_nonneg _)]
      ring
    have hmw := transferSquares_mulw c hc u X
    rw [← hvw] at hmw
    have hl2u : l2sq u = ∑ w, ‖Cb x w‖ ^ 2 * ‖dd w‖ / Real.sqrt (c w) := by
      unfold l2sq
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hu, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        Real.sq_sqrt (by positivity)]
      ring
    have hX4 : wNorm 4 c X ^ 4 = l2sq dd := by
      rw [transferSquares_w4_pow c hc]
      unfold l2sq
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hX, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        show Real.sqrt (‖dd w‖ * Real.sqrt (c w)) ^ 4 =
          (Real.sqrt (‖dd w‖ * Real.sqrt (c w)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (hc w).le]
      have := (hc w).ne'
      field_simp
    have hX0 := transferSquares_w4_nonneg c hc X
    have hX2 : wNorm 4 c X ^ 2 = Real.sqrt (l2sq dd) := by
      rw [← hX4, show wNorm 4 c X ^ 4 = (wNorm 4 c X ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hv0 := transferSquares_wp_nonneg (4 / 3) c hc (v x)
    have hsq : wNorm (4 / 3) c (v x) ^ 2 ≤ l2sq u * Real.sqrt (l2sq dd) := by
      have := pow_le_pow_left₀ hv0 hmw 2
      rw [mul_pow, Real.sq_sqrt (transferSquares_l2_nonneg _), hX2] at this
      exact this
    have hYsq : wNorm 4 c Y ^ 2 ≤ τ ^ 2 * (l2sq u * Real.sqrt (l2sq dd)) := by
      have := pow_le_pow_left₀ hY0 hYb 2
      rw [mul_pow] at this
      exact this.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
    rw [← hl2u]
    calc Real.sqrt (l2sq g) * wNorm 4 c Y * wNorm 4 c Y
        = Real.sqrt (l2sq g) * wNorm 4 c Y ^ 2 := by ring
      _ ≤ Real.sqrt (l2sq g) * (τ ^ 2 * (l2sq u * Real.sqrt (l2sq dd))) :=
          mul_le_mul_of_nonneg_left hYsq (Real.sqrt_nonneg _)
      _ = _ := by ring
  unfold rootFixed_hs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  simp_rw [hentry]
  have e2 : ∑ z, ‖f x‖ * ‖(A *ᵥ v x) z‖ ^ 2 * ‖g z‖ / (Real.sqrt (c x) * Real.sqrt (c z)) =
      ‖f x‖ / Real.sqrt (c x) * ∑ z, ‖(A *ᵥ v x) z‖ ^ 2 * ‖g z‖ / Real.sqrt (c z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := hs x
    have := hs z
    field_simp
  have e3 : ∑ w, ‖f x‖ * ‖Cb x w‖ ^ 2 * ‖dd w‖ / (Real.sqrt (c x) * Real.sqrt (c w)) =
      ‖f x‖ / Real.sqrt (c x) * ∑ w, ‖Cb x w‖ ^ 2 * ‖dd w‖ / Real.sqrt (c w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := hs x
    have := hs z
    field_simp
  rw [e2, e3]
  have hfx : 0 ≤ ‖f x‖ / Real.sqrt (c x) := by have := hs x; positivity
  calc ‖f x‖ / Real.sqrt (c x) * ∑ z, ‖(A *ᵥ v x) z‖ ^ 2 * ‖g z‖ / Real.sqrt (c z)
      ≤ ‖f x‖ / Real.sqrt (c x) * (τ ^ 2 * Real.sqrt (l2sq dd) * Real.sqrt (l2sq g) *
          ∑ w, ‖Cb x w‖ ^ 2 * ‖dd w‖ / Real.sqrt (c w)) :=
        mul_le_mul_of_nonneg_left (hinner x) hfx
    _ = _ := by ring

end Mixed

section Diamond

open Anderson2D.Host

variable {l : ℕ} (cg : CellGrid l)

/-- The cell weight `(1 + ε dist_grid(I, J))^{−3}` of the norm `‖·‖_⋄` of §10.2.3. -/
def rootFixed_wc (ε : ℝ) (I J : Fin cg.k₁ × Fin cg.k₂) : ℝ :=
  1 / (1 + ε * (cellDist cg I J : ℝ)) ^ 3

variable {cg}

/-- The cell weight is positive. -/
theorem rootFixed_wc_pos {ε : ℝ} (hε : 0 ≤ ε) (I J : Fin cg.k₁ × Fin cg.k₂) :
    0 < rootFixed_wc cg ε I J := by
  unfold rootFixed_wc
  have : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
  positivity

/-- The cell weight is at most one. -/
theorem rootFixed_wc_le {ε : ℝ} (hε : 0 ≤ ε) (I J : Fin cg.k₁ × Fin cg.k₂) :
    rootFixed_wc cg ε I J ≤ 1 := by
  unfold rootFixed_wc
  have : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by nlinarith)

/-- The cell weight of a cell to itself is one. -/
theorem rootFixed_wc_self (ε : ℝ) (I : Fin cg.k₁ × Fin cg.k₂) : rootFixed_wc cg ε I I = 1 := by
  simp [rootFixed_wc, rootFixed_cellDist_self]

variable [NeZero l]

variable (cg) in
/-- `‖v‖_⋄ ≤ t` (§10.2.3): `‖W_I v‖₂ ≤ t` for every cell `I`,
`W_I|_J = (1 + ε dist_grid(I, J))^{−3}`.
-/
def rootFixed_DL (ε : ℝ) (v : Site l → ℂ) (t : ℝ) : Prop :=
  ∀ I, ∑ a, rootFixed_wc cg ε I (cg.cell a) ^ 2 * ‖v a‖ ^ 2 ≤ t ^ 2

variable (cg) in
/-- The weighted vector `W_I v`. -/
def rootFixed_W (ε : ℝ) (I : Fin cg.k₁ × Fin cg.k₂) (v : Site l → ℂ) : Site l → ℂ :=
  fun a => ((rootFixed_wc cg ε I (cg.cell a) : ℝ) : ℂ) * v a

/-- `‖W_I v‖₂² = ∑ w_I(a)²|v_a|²`. -/
theorem rootFixed_W_l2 (ε : ℝ) (I : Fin cg.k₁ × Fin cg.k₂) (v : Site l → ℂ) :
    l2sq (rootFixed_W cg ε I v) = ∑ a, rootFixed_wc cg ε I (cg.cell a) ^ 2 * ‖v a‖ ^ 2 := by
  unfold l2sq rootFixed_W
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `‖·‖_⋄ ≤ t` in square-root form. -/
theorem rootFixed_DL_iff {ε : ℝ} {v : Site l → ℂ} {t : ℝ} (ht : 0 ≤ t) :
    rootFixed_DL cg ε v t ↔ ∀ I, Real.sqrt (l2sq (rootFixed_W cg ε I v)) ≤ t := by
  refine forall_congr' fun I => ?_
  rw [rootFixed_W_l2, Real.sqrt_le_left ht]

/-- The triangle inequality for `‖·‖_⋄`. -/
theorem rootFixed_DL_add {ε : ℝ} {u v : Site l → ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : rootFixed_DL cg ε u s) (hv : rootFixed_DL cg ε v t) :
    rootFixed_DL cg ε (u + v) (s + t) := by
  rw [rootFixed_DL_iff (add_nonneg hs ht)]
  rw [rootFixed_DL_iff hs] at hu
  rw [rootFixed_DL_iff ht] at hv
  intro I
  have e : rootFixed_W cg ε I (u + v) = rootFixed_W cg ε I u + rootFixed_W cg ε I v := by
    funext a
    simp only [rootFixed_W, Pi.add_apply]
    ring
  rw [e]
  exact (transferSquares_nrm_add _ _).trans (add_le_add (hu I) (hv I))

/-- A bound in `‖·‖_⋄` may be enlarged. -/
theorem rootFixed_DL_mono {ε : ℝ} {v : Site l → ℂ} {t t' : ℝ} (ht : 0 ≤ t) (h : t ≤ t')
    (hv : rootFixed_DL cg ε v t) : rootFixed_DL cg ε v t' := fun I =>
  (hv I).trans (pow_le_pow_left₀ ht h 2)

/-- `‖0‖_⋄ = 0`. -/
theorem rootFixed_DL_zero (ε t : ℝ) : rootFixed_DL cg ε 0 t := fun I => by
  simp only [Pi.zero_apply, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero]
  exact sq_nonneg t

/-- Every entry is at most the `‖·‖_⋄` bound. -/
theorem rootFixed_DL_entry {ε : ℝ} {v : Site l → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hv : rootFixed_DL cg ε v t) (a : Site l) : ‖v a‖ ≤ t := by
  have h := hv (cg.cell a)
  have h1 : rootFixed_wc cg ε (cg.cell a) (cg.cell a) ^ 2 * ‖v a‖ ^ 2 ≤
      ∑ b, rootFixed_wc cg ε (cg.cell a) (cg.cell b) ^ 2 * ‖v b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b => rootFixed_wc cg ε (cg.cell a) (cg.cell b) ^ 2 * ‖v b‖ ^ 2)
      (fun b _ => by positivity) (Finset.mem_univ a)
  rw [rootFixed_wc_self, one_pow, one_mul] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht (by norm_num)).1 (h1.trans h)

/-- `‖·‖_loc ≤ ‖·‖_⋄`. -/
theorem rootFixed_DL_loc {ε : ℝ} {v : Site l → ℂ} {t : ℝ} (hv : rootFixed_DL cg ε v t) :
    LocLe cg v t := fun I => by
  refine le_trans ?_ (hv I)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => cg.cell a = I)]
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (Finset.sum_nonneg fun _ _ => by positivity)
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_filter] at ha
  rw [ha.2, rootFixed_wc_self, one_pow, one_mul]

/-- Entries bounded by `t` give `‖v‖_⋄ ≤ √N t`. -/
theorem rootFixed_DL_of_entry {ε : ℝ} (hε : 0 ≤ ε) {v : Site l → ℂ} {t : ℝ}
    (hv : ∀ a, ‖v a‖ ≤ t) :
    rootFixed_DL cg ε v (Real.sqrt (Fintype.card (Site l)) * t) := fun I => by
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ a, rootFixed_wc cg ε I (cg.cell a) ^ 2 * ‖v a‖ ^ 2 ≤ ∑ _a : Site l, t ^ 2 :=
        Finset.sum_le_sum fun a _ => by
          have h1 := rootFixed_wc_le hε I (cg.cell a)
          have h0 := (rootFixed_wc_pos hε I (cg.cell a)).le
          have h2 : rootFixed_wc cg ε I (cg.cell a) ^ 2 ≤ 1 := pow_le_one₀ h0 h1
          have h3 : ‖v a‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv a) 2
          nlinarith [sq_nonneg ‖v a‖]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- `‖·‖_⋄ ≤ C_ε‖·‖_loc` with `C_ε = 4ε^{−3}` for `0 < ε ≤ 1`. -/
theorem rootFixed_DL_of_loc {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {v : Site l → ℂ} {t : ℝ}
    (hv : LocLe cg v t) : rootFixed_DL cg ε v (4 / ε ^ 3 * t) := fun I => by
  have hw : ∀ J, rootFixed_wc cg ε I J ^ 2 ≤ 1 / ε ^ 6 * (1 / (1 + (cellDist cg I J : ℝ)) ^ 4) :=
    fun J => by
      have hg : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
      have h1 : ε * (1 + (cellDist cg I J : ℝ)) ≤ 1 + ε * (cellDist cg I J : ℝ) := by nlinarith
      have h2 : (1 + (cellDist cg I J : ℝ)) ^ 4 ≤ (1 + (cellDist cg I J : ℝ)) ^ 6 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : ε ^ 6 * (1 + (cellDist cg I J : ℝ)) ^ 4 ≤
          ((1 + ε * (cellDist cg I J : ℝ)) ^ 3) ^ 2 :=
        calc ε ^ 6 * (1 + (cellDist cg I J : ℝ)) ^ 4 ≤ ε ^ 6 * (1 + (cellDist cg I J : ℝ)) ^ 6 :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (ε * (1 + (cellDist cg I J : ℝ))) ^ 6 := by ring
          _ ≤ (1 + ε * (cellDist cg I J : ℝ)) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
          _ = ((1 + ε * (cellDist cg I J : ℝ)) ^ 3) ^ 2 := by ring
      unfold rootFixed_wc
      rw [div_pow, one_pow, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) h3
  have e : ∑ a, rootFixed_wc cg ε I (cg.cell a) ^ 2 * ‖v a‖ ^ 2 =
      ∑ J, rootFixed_wc cg ε I J ^ 2 * ∑ a ∈ Probe.cellSet cg J, ‖v a‖ ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ cg.cell]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Probe.cellSet, Finset.mem_filter] at ha
    rw [ha.2]
  rw [e]
  calc ∑ J, rootFixed_wc cg ε I J ^ 2 * ∑ a ∈ Probe.cellSet cg J, ‖v a‖ ^ 2
      ≤ ∑ J, 1 / ε ^ 6 * (1 / (1 + (cellDist cg I J : ℝ)) ^ 4) * t ^ 2 :=
        Finset.sum_le_sum fun J _ => mul_le_mul (hw J) (hv J)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 1 / ε ^ 6 * t ^ 2 * ∑ J, 1 / (1 + (cellDist cg I J : ℝ)) ^ 4 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun J _ => by ring
    _ ≤ 1 / ε ^ 6 * t ^ 2 * 16 := mul_le_mul_of_nonneg_left (rootFixed_sum4 cg I) (by positivity)
    _ = (4 / ε ^ 3 * t) ^ 2 := by field_simp; ring

omit [NeZero l] in
/-- The weight ratios: `w_IJ/w_IK ≤ (1 + g_JK)³` and `|w_IJ/w_IK − 1| ≤ 7ε(1 + g_JK)³` for
`0 ≤ ε ≤ 1`. -/
theorem rootFixed_wc_ratio {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (I J K : Fin cg.k₁ × Fin cg.k₂) :
    rootFixed_wc cg ε I J / rootFixed_wc cg ε I K ≤ (1 + (cellDist cg J K : ℝ)) ^ 3 ∧
      |rootFixed_wc cg ε I J / rootFixed_wc cg ε I K - 1| ≤
        7 * ε * (1 + (cellDist cg J K : ℝ)) ^ 3 := by
  have h1 : ((cellDist cg I K : ℕ) : ℝ) ≤ (cellDist cg I J : ℕ) + (cellDist cg J K : ℕ) := by
    exact_mod_cast rootFixed_cellDist_tri cg I J K
  have h2 : ((cellDist cg I J : ℕ) : ℝ) ≤ (cellDist cg I K : ℕ) + (cellDist cg J K : ℕ) := by
    have := rootFixed_cellDist_tri cg I K J
    rw [rootFixed_cellDist_comm cg K J] at this
    exact_mod_cast this
  have er : rootFixed_wc cg ε I J / rootFixed_wc cg ε I K =
      ((1 + ε * ((cellDist cg I K : ℕ) : ℝ)) / (1 + ε * ((cellDist cg I J : ℕ) : ℝ))) ^ 3 := by
    unfold rootFixed_wc
    have : (0 : ℝ) ≤ cellDist cg I J := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ cellDist cg I K := Nat.cast_nonneg _
    rw [div_pow]
    field_simp
  rw [er]
  have hgJ : (0 : ℝ) ≤ (cellDist cg I J : ℕ) := Nat.cast_nonneg _
  have hgK : (0 : ℝ) ≤ (cellDist cg I K : ℕ) := Nat.cast_nonneg _
  have hg : (0 : ℝ) ≤ (cellDist cg J K : ℕ) := Nat.cast_nonneg _
  set gJ : ℝ := ((cellDist cg I J : ℕ) : ℝ)
  set gK : ℝ := ((cellDist cg I K : ℕ) : ℝ)
  set g : ℝ := ((cellDist cg J K : ℕ) : ℝ)
  set A := 1 + ε * gJ
  set B := 1 + ε * gK
  set δ := ε * g
  have hA : 1 ≤ A := by nlinarith
  have hB : 1 ≤ B := by nlinarith
  have hδ : 0 ≤ δ := mul_nonneg hε hg
  have hδg : δ ≤ g := by nlinarith
  have hBA : B ≤ A * (1 + δ) := by nlinarith
  have hAB : A ≤ B * (1 + δ) := by nlinarith
  have hq : B / A ≤ 1 + δ := by rw [div_le_iff₀ (by linarith)]; linarith
  have hq' : 1 / (1 + δ) ≤ B / A := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hq0 : 0 < B / A := by positivity
  have hX : (B / A) ^ 3 ≤ (1 + δ) ^ 3 := pow_le_pow_left₀ hq0.le hq 3
  have hX' : (1 / (1 + δ)) ^ 3 ≤ (B / A) ^ 3 := pow_le_pow_left₀ (by positivity) hq' 3
  have hpoly : (1 + δ) ^ 3 - 1 ≤ 7 * ε * (1 + g) ^ 3 := by
    have e : (1 + δ) ^ 3 - 1 = ε * (g * (3 + 3 * δ + δ ^ 2)) := by ring
    have h3 : 3 + 3 * δ + δ ^ 2 ≤ 3 + 3 * g + g ^ 2 := by nlinarith
    have h4 : g * (3 + 3 * δ + δ ^ 2) ≤ 7 * (1 + g) ^ 3 := by
      calc g * (3 + 3 * δ + δ ^ 2) ≤ g * (3 + 3 * g + g ^ 2) := mul_le_mul_of_nonneg_left h3 hg
        _ ≤ 7 * (1 + g) ^ 3 := by nlinarith [sq_nonneg g, pow_nonneg hg 3]
    rw [e]
    calc ε * (g * (3 + 3 * δ + δ ^ 2)) ≤ ε * (7 * (1 + g) ^ 3) := mul_le_mul_of_nonneg_left h4 hε
      _ = 7 * ε * (1 + g) ^ 3 := by ring
  refine ⟨hX.trans (pow_le_pow_left₀ (by linarith) (by linarith) 3), ?_⟩
  rw [abs_le]
  constructor
  · have hY : 1 - (1 / (1 + δ)) ^ 3 ≤ (1 + δ) ^ 3 - 1 := by
      set Y := (1 + δ) ^ 3
      have hY1 : 1 ≤ Y := one_le_pow₀ (by linarith)
      rw [div_pow, one_pow]
      rw [show 1 - 1 / Y = (Y - 1) / Y by field_simp]
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · linarith

/-- The weighted contraction behind the contraction of §10.2.3: if `‖Q‖ ≤ q`,
`‖P_JQP_K‖ ≤ B_Q p_JK`, `‖P_JNP_K‖ ≤ β₁p_JK` with `p` of exponent `e ≥ 7`, and `0 < ε ≤ 1`, then
`‖(Q + N)v‖_⋄ ≤ (q + 112εB_Q + 16β₁)‖v‖_⋄`. -/
theorem rootFixed_DL_mul {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (e : ℕ) (he : 7 ≤ e)
    (Q N : Matrix (Site l) (Site l) ℂ) (q BQ β₁ : ℝ) (hq : 0 ≤ q) (hBQ : 0 ≤ BQ)
    (hβ1 : 0 ≤ β₁) (hQ : OpNormLe Q q)
    (hQb : ∀ J K, OpNormLe (projOn (Probe.cellSet cg J) * Q * projOn (Probe.cellSet cg K))
      (BQ * rootFixed_P cg e J K))
    (hN : ∀ J K, OpNormLe (projOn (Probe.cellSet cg J) * N * projOn (Probe.cellSet cg K))
      (β₁ * rootFixed_P cg e J K))
    (v : Site l → ℂ) (t : ℝ) (ht : 0 ≤ t) (hv : rootFixed_DL cg ε v t) :
    rootFixed_DL cg ε ((Q + N) *ᵥ v) ((q + 112 * ε * BQ + 16 * β₁) * t) := by
  have hT0 : 0 ≤ q + 112 * ε * BQ + 16 * β₁ := by positivity
  rw [rootFixed_DL_iff (mul_nonneg hT0 ht)]
  rw [rootFixed_DL_iff ht] at hv
  intro I
  set w : Site l → ℝ := fun a => rootFixed_wc cg ε I (cg.cell a) with hw
  have hw0 : ∀ a, 0 < w a := fun a => rootFixed_wc_pos hε _ _
  set ρ : Fin cg.k₁ × Fin cg.k₂ → Fin cg.k₁ × Fin cg.k₂ → ℝ :=
    fun J K => rootFixed_wc cg ε I J / rootFixed_wc cg ε I K with hρ
  set E : Matrix (Site l) (Site l) ℂ := of fun x z =>
    ((ρ (cg.cell x) (cg.cell z) - 1 : ℝ) : ℂ) * Q x z +
      ((ρ (cg.cell x) (cg.cell z) : ℝ) : ℂ) * N x z
    with hE
  have hconj : rootFixed_W cg ε I ((Q + N) *ᵥ v) = (Q + E) *ᵥ rootFixed_W cg ε I v := by
    funext x
    simp only [rootFixed_W, mulVec, dotProduct, Finset.mul_sum, hE, Matrix.add_apply, of_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz : ((rootFixed_wc cg ε I (cg.cell z) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (rootFixed_wc_pos hε I (cg.cell z)).ne'
    simp only [hρ]
    push_cast
    field_simp
    ring
  have hblock : ∀ J K, projOn (Probe.cellSet cg J) * E * projOn (Probe.cellSet cg K) =
      ((ρ J K - 1 : ℝ) : ℂ) • (projOn (Probe.cellSet cg J) * Q * projOn (Probe.cellSet cg K)) +
        ((ρ J K : ℝ) : ℂ) • (projOn (Probe.cellSet cg J) * N * projOn (Probe.cellSet cg K)) := by
    intro J K
    ext x z
    simp only [transferSquares_block_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hE,
      of_apply, Probe.cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : cg.cell x = J <;> by_cases hz : cg.cell z = K <;> simp [hx, hz]
  have hEop : OpNormLe E (112 * ε * BQ + 16 * β₁) := by
    refine rootFixed_block_schur cg E
      (fun J K => (7 * ε * BQ + β₁) * rootFixed_P cg (e - 3) J K) _
      (fun J K => mul_nonneg (by positivity) (rootFixed_P_pos cg _ J K).le) (fun J K => ?_)
      (fun J => ?_) (fun K => ?_)
    · rw [hblock]
      obtain ⟨hr1, hr2⟩ := rootFixed_wc_ratio hε hε1 I J K
      have hP := (rootFixed_P_pos cg e J K).le
      have hshift : (1 + (cellDist cg J K : ℝ)) ^ 3 * rootFixed_P cg e J K =
          rootFixed_P cg (e - 3) J K := by
        have := rootFixed_P_shift cg (e - 3) J K
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hρ0 : 0 ≤ ρ J K := div_nonneg (rootFixed_wc_pos hε I J).le (rootFixed_wc_pos hε I K).le
      refine rootFixed_op_mono (by positivity) ?_ (rootFixed_op_add (by positivity) (by positivity)
        (rootFixed_op_smul (by positivity) (hQb J K) _)
        (rootFixed_op_smul (by positivity) (hN J K) _))
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hρ0,
        ← hshift]
      have h1 : |ρ J K - 1| * (BQ * rootFixed_P cg e J K) ≤
          7 * ε * (1 + (cellDist cg J K : ℝ)) ^ 3 * (BQ * rootFixed_P cg e J K) :=
        mul_le_mul_of_nonneg_right hr2 (by positivity)
      have h2 : ρ J K * (β₁ * rootFixed_P cg e J K) ≤
          (1 + (cellDist cg J K : ℝ)) ^ 3 * (β₁ * rootFixed_P cg e J K) :=
        mul_le_mul_of_nonneg_right hr1 (by positivity)
      nlinarith
    · rw [← Finset.mul_sum]
      calc (7 * ε * BQ + β₁) * ∑ K, rootFixed_P cg (e - 3) J K ≤ (7 * ε * BQ + β₁) * 16 :=
            mul_le_mul_of_nonneg_left (rootFixed_P_sum cg (by omega) J) (by positivity)
        _ = 112 * ε * BQ + 16 * β₁ := by ring
    · rw [← Finset.mul_sum]
      have : ∑ J, rootFixed_P cg (e - 3) J K ≤ 16 := by
        simp_rw [rootFixed_P_comm cg (e - 3) _ K]
        exact rootFixed_P_sum cg (by omega) K
      calc (7 * ε * BQ + β₁) * ∑ J, rootFixed_P cg (e - 3) J K ≤ (7 * ε * BQ + β₁) * 16 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 112 * ε * BQ + 16 * β₁ := by ring
  have hQE : OpNormLe (Q + E) (q + 112 * ε * BQ + 16 * β₁) := by
    have := rootFixed_op_add hq (by positivity) hQ hEop
    rwa [← add_assoc] at this
  rw [hconj]
  calc Real.sqrt (l2sq ((Q + E) *ᵥ rootFixed_W cg ε I v))
      ≤ (q + 112 * ε * BQ + 16 * β₁) * Real.sqrt (l2sq (rootFixed_W cg ε I v)) :=
        transferSquares_op_nrm hQE hT0 _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hv I) hT0

/-- `K₀λⁿ` becomes small for `0 ≤ λ < 1`. -/
theorem rootFixed_geom_small {K₀ lam : ℝ} (hK : 0 ≤ K₀) (hl0 : 0 ≤ lam) (hl : lam < 1) {η : ℝ}
    (hη : 0 < η) : ∃ n : ℕ, K₀ * lam ^ n < η := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hη (by linarith : (0 : ℝ) < K₀ + 1)) hl
  refine ⟨n, ?_⟩
  have h1 : lam ^ n * (K₀ + 1) < η := by rwa [lt_div_iff₀ (by linarith)] at hn
  have h2 : 0 ≤ lam ^ n := pow_nonneg hl0 n
  nlinarith

/-- The fixed point of §10.2.3 by iteration: a map `Φ` with `‖Φ(0)‖_⋄ ≤ t₀` that contracts
`‖·‖_⋄` by `λ < 1` on the ball `‖·‖_⋄ ≤ R`, with `t₀ + λR ≤ R`, has a fixed point in the ball. -/
theorem rootFixed_fixed {ε : ℝ} (hε : 0 ≤ ε) (Φ : (Site l → ℂ) → (Site l → ℂ)) (R t₀ lam : ℝ)
    (hR : 0 ≤ R) (ht₀ : 0 ≤ t₀) (hl0 : 0 ≤ lam) (hl : lam < 1) (hball : t₀ + lam * R ≤ R)
    (h0 : rootFixed_DL cg ε (Φ 0) t₀)
    (hc : ∀ u v, rootFixed_DL cg ε u R → rootFixed_DL cg ε v R → ∀ t, 0 ≤ t →
      rootFixed_DL cg ε (u - v) t → rootFixed_DL cg ε (Φ u - Φ v) (lam * t)) :
    ∃ v, rootFixed_DL cg ε v R ∧ Φ v = v := by
  set d : ℕ → Site l → ℂ := fun n => Φ^[n] 0 with hd
  have hsucc : ∀ n, d (n + 1) = Φ (d n) := fun n => by
    simp only [hd, Function.iterate_succ_apply']
  have hstep : ∀ n, rootFixed_DL cg ε (d n) R ∧
      rootFixed_DL cg ε (d (n + 1) - d n) (lam ^ n * t₀) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa [hd] using rootFixed_DL_zero (cg := cg) ε R, ?_⟩
      simpa [hd] using h0
    | succ n ih =>
      have hn1 : rootFixed_DL cg ε (d (n + 1)) R := by
        have h1 := hc (d n) 0 ih.1 (rootFixed_DL_zero ε R) R hR (by simpa using ih.1)
        have h2 := rootFixed_DL_add (mul_nonneg hl0 hR) ht₀ h1 h0
        rw [sub_add_cancel, ← hsucc] at h2
        exact rootFixed_DL_mono (by positivity) (by linarith) h2
      refine ⟨hn1, ?_⟩
      have h3 := hc (d (n + 1)) (d n) hn1 ih.1 _ (by positivity) ih.2
      rw [← hsucc, ← hsucc] at h3
      rwa [pow_succ, mul_comm (lam ^ n) lam, mul_assoc]
  have hent : ∀ n x, dist (d n x) (d (n + 1) x) ≤ t₀ * lam ^ n := fun n x => by
    rw [dist_comm, dist_eq_norm, mul_comm]
    exact rootFixed_DL_entry (by positivity) (hstep n).2 x
  have hlim : ∀ x, ∃ L : ℂ, Filter.Tendsto (fun n => d n x) Filter.atTop (nhds L) := fun x =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric lam t₀ hl (hent · x))
  choose L hL using hlim
  set δ : ℕ → ℝ := fun n => t₀ * lam ^ n / (1 - lam) with hδ
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => div_nonneg (by positivity) (by linarith)
  have hclose : ∀ n x, ‖L x - d n x‖ ≤ δ n := fun n x => by
    rw [← dist_eq_norm, dist_comm]
    exact dist_le_of_le_geometric_of_tendsto lam t₀ hl (hent · x) (hL x) n
  set sN := Real.sqrt (Fintype.card (Site l)) with hsN
  have hsN0 : 0 ≤ sN := Real.sqrt_nonneg _
  have hLd : ∀ n, rootFixed_DL cg ε (L - d n) (sN * δ n) := fun n =>
    rootFixed_DL_of_entry hε fun x => hclose n x
  have hsmall : ∀ η : ℝ, 0 < η → ∃ n, (sN + 1) * δ n < η := fun η hη => by
    obtain ⟨n, hn⟩ := rootFixed_geom_small (K₀ := (sN + 1) * t₀ / (1 - lam))
      (by have : 0 < 1 - lam := by linarith
          positivity) hl0 hl hη
    refine ⟨n, lt_of_le_of_lt (le_of_eq ?_) hn⟩
    rw [hδ]
    ring
  have hLR : rootFixed_DL cg ε L R := fun I => by
    rw [← Real.sqrt_le_left hR]
    refine le_of_forall_pos_lt_add fun η hη => ?_
    obtain ⟨n, hn⟩ := hsmall η hη
    have h1 := rootFixed_DL_add hR (mul_nonneg hsN0 (hδ0 n)) (hstep n).1 (hLd n)
    rw [add_sub_cancel] at h1
    have h2 := (Real.sqrt_le_left (by positivity)).2 (h1 I)
    have h3 : sN * δ n ≤ (sN + 1) * δ n := by nlinarith [hδ0 n]
    linarith
  refine ⟨L, hLR, ?_⟩
  funext x
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_lt_add fun η hη => ?_) (norm_nonneg _)
  rw [zero_add]
  obtain ⟨n, hn⟩ := hsmall η hη
  have h1 := hc L (d n) hLR (hstep n).1 _ (mul_nonneg hsN0 (hδ0 n)) (hLd n)
  rw [← hsucc] at h1
  have h2 := rootFixed_DL_entry (by positivity) h1 x
  have h3 := hclose (n + 1) x
  have h4 : δ (n + 1) ≤ δ n := by
    rw [hδ]
    have : 0 < 1 - lam := by linarith
    refine div_le_div_of_nonneg_right ?_ this.le
    rw [pow_succ]
    have := mul_nonneg ht₀ (pow_nonneg hl0 n)
    nlinarith
  have h5 : lam * (sN * δ n) ≤ sN * δ n := by
    have := mul_nonneg hsN0 (hδ0 n)
    nlinarith
  have e : Φ L x - L x = (Φ L - d (n + 1)) x + (d (n + 1) x - L x) := by
    simp only [Pi.sub_apply]
    ring
  rw [e]
  calc ‖(Φ L - d (n + 1)) x + (d (n + 1) x - L x)‖
      ≤ ‖(Φ L - d (n + 1)) x‖ + ‖d (n + 1) x - L x‖ := norm_add_le _ _
    _ ≤ lam * (sN * δ n) + δ (n + 1) := by
        refine add_le_add h2 ?_
        rw [norm_sub_rev]
        exact h3
    _ ≤ (sN + 1) * δ n := by nlinarith
    _ < η := hn

end Diamond

section Field

variable {l : ℕ} [NeZero l]

/-- The multiplier `F_d = diag(d/a)`, `a = √c`, of (10.18). -/
def rootFixed_F (d : RespData l) (dd : Site l → ℂ) : Matrix (Site l) (Site l) ℂ :=
  diagonal fun a => dd a / ((Real.sqrt (d.mass a) : ℝ) : ℂ)

/-- `R F_d R = √(𝔪β) diag(d)`. -/
theorem rootFixed_RFR (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (dd : Site l → ℂ) :
    Rmat d * rootFixed_F d dd * Rmat d = ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) • diagonal dd := by
  have hh : 0 < d.h := div_pos hβ hm
  have key : ∀ a, Real.sqrt (d.β * d.y a) * Real.sqrt (d.β * d.y a) /
      Real.sqrt (d.mass a) = Real.sqrt (d.m * d.β) := fun a => by
    have hya := hy a
    rw [Real.mul_self_sqrt (mul_pos hβ hya).le, RespData.mass, Real.sqrt_mul hh.le,
      Real.sqrt_sq hya.le]
    have hs : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
    rw [div_eq_iff (by positivity)]
    have e : Real.sqrt (d.m * d.β) * Real.sqrt d.h = d.β := by
      rw [← Real.sqrt_mul (by positivity), RespData.h]
      rw [show d.m * d.β * (d.β / d.m) = d.β ^ 2 by field_simp]
      exact Real.sqrt_sq hβ.le
    calc d.β * d.y a = Real.sqrt (d.m * d.β) * Real.sqrt d.h * d.y a := by rw [e]
      _ = _ := by ring
  ext a b
  simp only [Rmat, rootFixed_F, diagonal_mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq]
    rw [← key a]
    push_cast
    ring
  · simp [diagonal_apply_ne _ hab]

/-- `F_d u = (d_a u_a/a_a)_a`. -/
theorem rootFixed_F_mulVec (d : RespData l) (dd u : Site l → ℂ) :
    rootFixed_F d dd *ᵥ u = fun a => dd a * u a / ((Real.sqrt (d.mass a) : ℝ) : ℂ) := by
  funext a
  rw [rootFixed_F, mulVec_diagonal]
  ring

/-- The pencil `(G^b)⁻¹ − √(𝔪β) diag(d)` of (10.18). -/
def rootFixed_Pd (d : RespData l) (Gb : Matrix (Site l) (Site l) ℂ) (dd : Site l → ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  Gb⁻¹ - ((Real.sqrt (d.m * d.β) : ℝ) : ℂ) • diagonal dd

/-- `G(d)` is the inverse of the pencil. -/
theorem rootFixed_gField_eq (d : RespData l) (Gb : Matrix (Site l) (Site l) ℂ)
    (dd : Site l → ℂ) : gField d Gb dd = (rootFixed_Pd d Gb dd)⁻¹ := rfl

/-- (10.18), the inverse: under the mixed cell bound `L p_IK` of `C^b = RG^bR`,
`‖d‖_loc ≤ r` and `LrZ ≤ 1/2`, `Z ≥ 16`, the pencil `(G^b)⁻¹ − √(𝔪β) diag(d)` is invertible. -/
theorem rootFixed_unit (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det) (e : ℕ)
    (he : 4 ≤ e) (L r Zc : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r) (hZ : 16 ≤ Zc)
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) d.mass w)
    (dd : Site l → ℂ) (hdd : LocLe cg dd r) (hsmall : L * r * Zc ≤ 1 / 2) :
    IsUnit (rootFixed_Pd d Gb dd).det := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set s : ℂ := ((Real.sqrt (d.m * d.β) : ℝ) : ℂ)
  have h1 : Gb⁻¹ *ᵥ v = (s • diagonal dd) *ᵥ v := by
    rw [rootFixed_Pd, sub_mulVec, sub_eq_zero] at hv
    exact hv
  have h2 : v = Gb *ᵥ ((s • diagonal dd) *ᵥ v) := by
    rw [← h1, mulVec_mulVec, mul_nonsing_inv _ hGb, one_mulVec]
  set u := Rmat d *ᵥ v with hu
  have heq : u = 0 + (Rmat d * Gb * Rmat d) *ᵥ
      fun a => dd a * u a / ((Real.sqrt (d.mass a) : ℝ) : ℂ) := by
    rw [zero_add, ← rootFixed_F_mulVec, hu, mulVec_mulVec, mulVec_mulVec,
      show Rmat d * Gb * Rmat d * rootFixed_F d dd * Rmat d =
        Rmat d * Gb * (Rmat d * rootFixed_F d dd * Rmat d) by simp only [Matrix.mul_assoc],
      rootFixed_RFR d hm hβ hy dd, ← mulVec_mulVec, ← mulVec_mulVec, ← h2]
  have hap := rootFixed_apriori cg d.mass hc (Rmat d * Gb * Rmat d) e L r Zc 0 hL hr hCb dd hdd
    (fun _ => 1) (fun _ => one_pos) (fun I => by
      simp only [mul_one]
      exact (rootFixed_P_sum cg he I).trans hZ) hsmall u 0 (fun I => by
      rw [mulVec_zero, transferSquares_w4_zero]
      simp) heq
  have hu0 : u = 0 := by
    funext a
    have h3 := hap (cg.cell a)
    simp only [mul_zero, zero_mul] at h3
    have h4 := transferSquares_w4_entry d.mass hc (projOn (Probe.cellSet cg (cg.cell a)) *ᵥ u) a
    have h5 : wNorm 4 d.mass (projOn (Probe.cellSet cg (cg.cell a)) *ᵥ u) = 0 :=
      le_antisymm h3 (transferSquares_w4_nonneg d.mass hc _)
    rw [h5] at h4
    simp only [rootFixed_proj_cell, ite_true] at h4
    have h6 : (d.mass a)⁻¹ * ‖u a‖ ^ 4 = 0 :=
      le_antisymm (by simpa using h4) (by have := hc a; positivity)
    have h7 : ‖u a‖ ^ 4 = 0 := by
      rcases mul_eq_zero.1 h6 with h | h
      · exact absurd h (inv_ne_zero (hc a).ne')
      · exact h
    simpa using h7
  apply hv0
  funext a
  have := congrFun hu0 a
  simp only [hu, Rmat, mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at this
  rcases this with h | h
  · exfalso
    have : 0 < Real.sqrt (d.β * d.y a) := Real.sqrt_pos.2 (mul_pos hβ (hy a))
    exact this.ne' (by exact_mod_cast h)
  · exact h

/-- The resolvent identity `G(d) = G^b + G^b √(𝔪β) diag(d) G(d)` of (10.18). -/
theorem rootFixed_G_eq (d : RespData l) (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det)
    (dd : Site l → ℂ) (hP : IsUnit (rootFixed_Pd d Gb dd).det) :
    gField d Gb dd = Gb + Gb * (((Real.sqrt (d.m * d.β) : ℝ) : ℂ) • diagonal dd) *
      gField d Gb dd := by
  have h1 : Gb * (rootFixed_Pd d Gb dd * gField d Gb dd) = Gb := by
    rw [rootFixed_gField_eq, mul_nonsing_inv _ hP, Matrix.mul_one]
  rw [rootFixed_Pd, Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, mul_nonsing_inv _ hGb,
    Matrix.one_mul, ← Matrix.mul_assoc] at h1
  calc gField d Gb dd = (gField d Gb dd - Gb * (((Real.sqrt (d.m * d.β) : ℝ) : ℂ) •
        diagonal dd) * gField d Gb dd) + Gb * (((Real.sqrt (d.m * d.β) : ℝ) : ℂ) •
        diagonal dd) * gField d Gb dd := by abel
    _ = _ := by rw [h1]

/-- (10.18), the identity `A(d) = C^b + C^b F_d A(d)`, `A(d) = RG(d)R`. -/
theorem rootFixed_A_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det) (dd : Site l → ℂ)
    (hP : IsUnit (rootFixed_Pd d Gb dd).det) :
    Rmat d * gField d Gb dd * Rmat d = Rmat d * Gb * Rmat d +
      Rmat d * Gb * Rmat d * rootFixed_F d dd * (Rmat d * gField d Gb dd * Rmat d) := by
  conv_lhs => rw [rootFixed_G_eq d Gb hGb dd hP]
  rw [← rootFixed_RFR d hm hβ hy dd]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- The column identity `z_x = z^b_x + C^b F_d z_x`, `z_x = RG(d)e_x`, `z^b_x = RG^be_x`. -/
theorem rootFixed_col_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det) (dd : Site l → ℂ)
    (hP : IsUnit (rootFixed_Pd d Gb dd).det) (w : Site l → ℂ) :
    (Rmat d * gField d Gb dd) *ᵥ w = (Rmat d * Gb) *ᵥ w + (Rmat d * Gb * Rmat d) *ᵥ
      fun a => dd a * ((Rmat d * gField d Gb dd) *ᵥ w) a / ((Real.sqrt (d.mass a) : ℝ) : ℂ) := by
  rw [← rootFixed_F_mulVec, mulVec_mulVec, mulVec_mulVec, ← add_mulVec]
  congr 1
  conv_lhs => rw [rootFixed_G_eq d Gb hGb dd hP]
  rw [← rootFixed_RFR d hm hβ hy dd]
  simp only [Matrix.mul_add, Matrix.mul_assoc]

/-- `G(d)` is symmetric for symmetric `G^b`. -/
theorem rootFixed_G_symm (d : RespData l) (Gb : Matrix (Site l) (Site l) ℂ) (hGs : Gbᵀ = Gb)
    (dd : Site l → ℂ) : (gField d Gb dd)ᵀ = gField d Gb dd := by
  rw [rootFixed_gField_eq, transpose_nonsing_inv, rootFixed_Pd, transpose_sub, transpose_smul,
    diagonal_transpose, transpose_nonsing_inv, hGs]

/-- `A(d) = RG(d)R` is symmetric for symmetric `G^b`. -/
theorem rootFixed_A_symm (d : RespData l) (Gb : Matrix (Site l) (Site l) ℂ) (hGs : Gbᵀ = Gb)
    (dd : Site l → ℂ) : (Rmat d * gField d Gb dd * Rmat d)ᵀ = Rmat d * gField d Gb dd * Rmat d := by
  rw [transpose_mul, transpose_mul, rootFixed_G_symm d Gb hGs, Rmat, diagonal_transpose,
    Matrix.mul_assoc]

/-- (10.18): `‖1_I A(d) 1_J‖_{4/3,c→4,c} ≤ 2L p_IJ`. -/
theorem rootFixed_A_mixed (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det) (e : ℕ)
    (he : 4 ≤ e) (L r : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) d.mass w)
    (dd : Site l → ℂ) (hdd : LocLe cg dd r) (hsmall : L * r * (2 ^ e * 32) ≤ 1 / 2)
    (hP : IsUnit (rootFixed_Pd d Gb dd).det) (I J : Fin cg.k₁ × Fin cg.k₂) (v : Site l → ℂ)
    (hv : ∀ a ∉ Probe.cellSet cg J, v a = 0) :
    wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * gField d Gb dd * Rmat d) *ᵥ v)) ≤
      2 * L * rootFixed_P cg e I J * wNorm (4 / 3) d.mass v := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  have heq : (Rmat d * gField d Gb dd * Rmat d) *ᵥ v = (Rmat d * Gb * Rmat d) *ᵥ v +
      (Rmat d * Gb * Rmat d) *ᵥ fun a => dd a * ((Rmat d * gField d Gb dd * Rmat d) *ᵥ v) a /
        ((Real.sqrt (d.mass a) : ℝ) : ℂ) := by
    rw [← rootFixed_F_mulVec, mulVec_mulVec, mulVec_mulVec, ← add_mulVec]
    congr 1
    conv_lhs => rw [rootFixed_A_eq d hm hβ hy Gb hGb dd hP]
  have hW := transferSquares_wp_nonneg (4 / 3) d.mass hc v
  have := rootFixed_apriori cg d.mass hc (Rmat d * Gb * Rmat d) e L r (2 ^ e * 32)
    (L * wNorm (4 / 3) d.mass v) hL hr hCb dd hdd (fun K => rootFixed_P cg e K J)
    (fun K => rootFixed_P_pos cg e K J) (fun I' => rootFixed_P_conv cg he I' J) hsmall
    ((Rmat d * gField d Gb dd * Rmat d) *ᵥ v)
    ((Rmat d * Gb * Rmat d) *ᵥ v) (fun K => by
      have := hCb K J v hv
      linarith [show L * rootFixed_P cg e K J * wNorm (4 / 3) d.mass v =
        L * wNorm (4 / 3) d.mass v * rootFixed_P cg e K J by ring]) heq I
  linarith [show 2 * (L * wNorm (4 / 3) d.mass v) * rootFixed_P cg e I J =
    2 * L * rootFixed_P cg e I J * wNorm (4 / 3) d.mass v by ring]

end Field

section Squares

variable {l : ℕ} [NeZero l]

/-- The absolute pairing with `K^b`: for `f` on `I` and `w` on `K`,
`∑ |f_x| β|G^b_xz|² |w_z| ≤ B' p ‖f‖₂‖w‖₂` when `‖P_I K^b P_K‖ ≤ B'p`. -/
theorem rootFixed_kpair (d : RespData l) (Gb : Matrix (Site l) (Site l) ℂ) (U V : Finset (Site l))
    (t : ℝ) (ht : 0 ≤ t)
    (hK : OpNormLe (projOn U * kMat ⟨d.m, d.β, Gb, d.ν⟩ * projOn V) t)
    (f w : Site l → ℂ) (hf : ∀ a ∉ U, f a = 0) (hw : ∀ a ∉ V, w a = 0) :
    ∑ x, ∑ z, ‖f x‖ * (d.β * ‖Gb x z‖ ^ 2) * ‖w z‖ ≤
      t * Real.sqrt (l2sq f) * Real.sqrt (l2sq w) := by
  have h := rootFixed_pair ht hK (fun x => ((‖f x‖ : ℝ) : ℂ)) (fun z => ((‖w z‖ : ℝ) : ℂ))
  have e : ∑ a, ∑ b, ((‖f a‖ : ℝ) : ℂ) * (projOn U * kMat ⟨d.m, d.β, Gb, d.ν⟩ * projOn V) a b *
      ((‖w b‖ : ℝ) : ℂ) = ((∑ x, ∑ z, ‖f x‖ * (d.β * ‖Gb x z‖ ^ 2) * ‖w z‖ : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [transferSquares_block_apply]
    simp only [kMat, of_apply]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ V <;> simp [ha, hb, hf, hw]
  have hl : ∀ v : Site l → ℂ, l2sq (fun x => ((‖v x‖ : ℝ) : ℂ)) = l2sq v := fun v => by
    simp only [l2sq, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rw [e, hl, hl, Complex.norm_real] at h
  exact (le_abs_self _).trans h

/-- (10.19), the Hilbert–Schmidt bound of the correction: for `f` on `I` and `g`
on `J`, `√hs(f, A(d) − C^b, g) ≤ 2LrZ √(𝔪B'p_IJ‖f‖₂‖g‖₂)`, `Z = 2^e·32`, when
`‖P_I K^b P_K‖ ≤ B'p_IK`. -/
theorem rootFixed_hs_X (d : RespData l) (cg : CellGrid l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (Gb : Matrix (Site l) (Site l) ℂ) (hGb : IsUnit Gb.det)
    (hGs : Gbᵀ = Gb) (e : ℕ) (he : 8 ≤ e) (L r B' : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hB' : 0 ≤ B')
    (hCb : ∀ I K (w : Site l → ℂ), (∀ a ∉ Probe.cellSet cg K, w a = 0) →
      wNorm 4 d.mass (projOn (Probe.cellSet cg I) *ᵥ ((Rmat d * Gb * Rmat d) *ᵥ w)) ≤
        L * rootFixed_P cg e I K * wNorm (4 / 3) d.mass w)
    (hKb : ∀ I K, OpNormLe (projOn (Probe.cellSet cg I) * kMat ⟨d.m, d.β, Gb, d.ν⟩ *
      projOn (Probe.cellSet cg K)) (B' * rootFixed_P cg e I K))
    (dd : Site l → ℂ) (hdd : LocLe cg dd r) (hsmall : L * r * (2 ^ e * 32) ≤ 1 / 2)
    (hP : IsUnit (rootFixed_Pd d Gb dd).det) (I J : Fin cg.k₁ × Fin cg.k₂) (f g : Site l → ℂ)
    (hf : ∀ a ∉ Probe.cellSet cg I, f a = 0) (hg : ∀ a ∉ Probe.cellSet cg J, g a = 0) :
    Real.sqrt (rootFixed_hs d.mass f (Rmat d * gField d Gb dd * Rmat d - Rmat d * Gb * Rmat d) g)
      ≤ 2 * L * r * (2 ^ e * 32) * Real.sqrt (d.m * B' * rootFixed_P cg e I J *
        (Real.sqrt (l2sq f) * Real.sqrt (l2sq g))) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hc : ∀ a, 0 < d.mass a := fun a => by
    have := hy a
    unfold RespData.mass
    positivity
  set Cb := Rmat d * Gb * Rmat d with hCbdef
  set A := Rmat d * gField d Gb dd * Rmat d with hAdef
  set Z : ℝ := 2 ^ e * 32 with hZ
  set dK : Fin cg.k₁ × Fin cg.k₂ → Site l → ℂ := fun K => projOn (Probe.cellSet cg K) *ᵥ dd
    with hdK
  have hFsum : rootFixed_F d dd = ∑ K, rootFixed_F d (dK K) := by
    ext a b
    simp only [rootFixed_F, Matrix.sum_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      rw [← Finset.sum_div]
      congr 1
      have := congrFun (rootFixed_cells_sum cg dd) a
      rw [Finset.sum_apply] at this
      exact this.symm
    · simp [hab]
  have hX : A - Cb = ∑ K, Cb * rootFixed_F d (dK K) * A := by
    have h1 := rootFixed_A_eq d hm hβ hy Gb hGb dd hP
    rw [← hAdef, ← hCbdef] at h1
    have h2 : A - Cb = Cb * rootFixed_F d dd * A := by
      rw [sub_eq_iff_eq_add']
      exact h1
    rw [h2, hFsum, Matrix.mul_sum, Matrix.sum_mul]
  have hAs : Aᵀ = A := rootFixed_A_symm d Gb hGs dd
  set F := Real.sqrt (l2sq f)
  set G' := Real.sqrt (l2sq g)
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G' := Real.sqrt_nonneg _
  set U := Real.sqrt (d.m * B' * (F * G')) with hU
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hterm : ∀ K, Real.sqrt (rootFixed_hs d.mass f (Cb * rootFixed_F d (dK K) * A) g) ≤
      2 * L * r * U * (Real.sqrt (rootFixed_P cg e I K) * Real.sqrt (rootFixed_P cg e K J)) :=
    fun K => by
      have hdKs : ∀ a ∉ Probe.cellSet cg K, dK K a = 0 := fun a ha => by
        simp [hdK, transferSquares_proj_apply, ha]
      have hτ : ∀ v : Site l → ℂ, (∀ a ∉ Probe.cellSet cg K, v a = 0) →
          wNorm 4 d.mass (projOn (Probe.cellSet cg J) *ᵥ (A *ᵥ v)) ≤
            2 * L * rootFixed_P cg e J K * wNorm (4 / 3) d.mass v := fun v hv =>
        rootFixed_A_mixed d cg hm hβ hy Gb hGb e (by omega) L r hL hr hCb dd hdd hsmall hP J K v hv
      have h1 := rootFixed_hs_prod d.mass hc Cb A hAs (Probe.cellSet cg K) (Probe.cellSet cg J)
        (dK K) hdKs (2 * L * rootFixed_P cg e J K) hτ f g hg
      have h2 : rootFixed_hs d.mass f Cb (dK K) ≤
          d.m * (B' * rootFixed_P cg e I K * F * Real.sqrt (l2sq (dK K))) := by
        rw [hCbdef, rootFixed_hs_C d hm hβ hy Gb f (dK K)]
        exact mul_le_mul_of_nonneg_left (rootFixed_kpair d Gb _ _ _
          (mul_nonneg hB' (rootFixed_P_pos cg e I K).le) (hKb I K) f (dK K) hf hdKs) hm.le
      have hw : Real.sqrt (l2sq (dK K)) ≤ r := by
        rw [hdK, rootFixed_l2_proj, ← Real.sqrt_sq hr]
        exact Real.sqrt_le_sqrt (hdd K)
      have hw0 : 0 ≤ Real.sqrt (l2sq (dK K)) := Real.sqrt_nonneg _
      have hPJK : rootFixed_P cg e J K ^ 2 ≤ rootFixed_P cg e K J := by
        rw [rootFixed_P_comm cg e J K, sq]
        exact mul_le_of_le_one_left (rootFixed_P_pos cg e K J).le (rootFixed_P_le_one cg e K J)
      have hPIK := (rootFixed_P_pos cg e I K).le
      have hPKJ := (rootFixed_P_pos cg e K J).le
      have h3 : rootFixed_hs d.mass f (Cb * rootFixed_F d (dK K) * A) g ≤
          (2 * L * r * U * (Real.sqrt (rootFixed_P cg e I K) *
            Real.sqrt (rootFixed_P cg e K J))) ^ 2 := by
        refine h1.trans ?_
        have hU2 : U ^ 2 = d.m * B' * (F * G') := Real.sq_sqrt (by positivity)
        have e2 : (2 * L * r * U * (Real.sqrt (rootFixed_P cg e I K) *
            Real.sqrt (rootFixed_P cg e K J))) ^ 2 =
            4 * L ^ 2 * r ^ 2 * (d.m * B' * (F * G')) * rootFixed_P cg e I K *
              rootFixed_P cg e K J := by
          simp only [mul_pow, Real.sq_sqrt hPIK, Real.sq_sqrt hPKJ, hU2]
          ring
        rw [e2]
        calc (2 * L * rootFixed_P cg e J K) ^ 2 * Real.sqrt (l2sq (dK K)) * G' *
              rootFixed_hs d.mass f Cb (dK K)
            ≤ (2 * L * rootFixed_P cg e J K) ^ 2 * Real.sqrt (l2sq (dK K)) * G' *
              (d.m * (B' * rootFixed_P cg e I K * F * Real.sqrt (l2sq (dK K)))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 4 * L ^ 2 * rootFixed_P cg e J K ^ 2 * Real.sqrt (l2sq (dK K)) ^ 2 *
              (d.m * B' * (F * G')) * rootFixed_P cg e I K := by ring
          _ ≤ 4 * L ^ 2 * rootFixed_P cg e K J * r ^ 2 * (d.m * B' * (F * G')) *
              rootFixed_P cg e I K := by
              gcongr
          _ = _ := by ring
      calc Real.sqrt (rootFixed_hs d.mass f (Cb * rootFixed_F d (dK K) * A) g)
          ≤ Real.sqrt ((2 * L * r * U * (Real.sqrt (rootFixed_P cg e I K) *
            Real.sqrt (rootFixed_P cg e K J))) ^ 2) := Real.sqrt_le_sqrt h3
        _ = _ := Real.sqrt_sq (by positivity)
  rw [hX]
  refine (rootFixed_hs_sum _ _ _ _ _).trans ?_
  calc ∑ K, Real.sqrt (rootFixed_hs d.mass f (Cb * rootFixed_F d (dK K) * A) g)
      ≤ ∑ K, 2 * L * r * U * (Real.sqrt (rootFixed_P cg e I K) *
          Real.sqrt (rootFixed_P cg e K J)) := Finset.sum_le_sum fun K _ => hterm K
    _ = 2 * L * r * U * ∑ K, Real.sqrt (rootFixed_P cg e I K) *
          Real.sqrt (rootFixed_P cg e K J) := by rw [Finset.mul_sum]
    _ ≤ 2 * L * r * U * (Z * Real.sqrt (rootFixed_P cg e I J)) :=
        mul_le_mul_of_nonneg_left (rootFixed_sqrtP_conv cg he I J) (by positivity)
    _ = _ := by
        rw [hU, show d.m * B' * rootFixed_P cg e I J * (F * G') =
          d.m * B' * (F * G') * rootFixed_P cg e I J by ring,
          Real.sqrt_mul' _ (rootFixed_P_pos cg e I J).le]
        ring

/-- The pairing of two entrywise products:
`|∑ f_xg_z(A_xzA'_xz − B_xzB'_xz)/(𝔪a_xa_z)| ≤ (√hs(A−B)√hs(A') + √hs(B)√hs(A'−B'))/𝔪`. -/
theorem rootFixed_pair_core (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (f g : Site l → ℂ) (A A' B B' : Matrix (Site l) (Site l) ℂ) :
    ‖∑ x, ∑ z, (A x z * A' x z - B x z * B' x z) /
        ((d.m * (Real.sqrt (d.mass x) * Real.sqrt (d.mass z)) : ℝ) : ℂ) * (f x * g z)‖ ≤
      (Real.sqrt (rootFixed_hs d.mass f (A - B) g) * Real.sqrt (rootFixed_hs d.mass f A' g) +
        Real.sqrt (rootFixed_hs d.mass f B g) * Real.sqrt (rootFixed_hs d.mass f (A' - B') g)) /
        d.m := by
  have hs : ∀ a, 0 < Real.sqrt (d.mass a) := fun a => Real.sqrt_pos.2 (hc a)
  have h1 := rootFixed_hs_pair d.mass hc f g (A - B) A'
  have h2 := rootFixed_hs_pair d.mass hc f g B (A' - B')
  rw [le_div_iff₀ hm]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hm.le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hm.le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  have hxz : 0 < Real.sqrt (d.mass x) * Real.sqrt (d.mass z) := mul_pos (hs x) (hs z)
  have e : A x z * A' x z - B x z * B' x z =
      (A - B) x z * A' x z + B x z * (A' - B') x z := by
    simp only [Matrix.sub_apply]
    ring
  rw [e, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul]
  have h3 : ‖(A - B) x z * A' x z + B x z * (A' - B') x z‖ ≤
      ‖(A - B) x z‖ * ‖A' x z‖ + ‖B x z‖ * ‖(A' - B') x z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  calc ‖(A - B) x z * A' x z + B x z * (A' - B') x z‖ /
        (d.m * (Real.sqrt (d.mass x) * Real.sqrt (d.mass z))) * (‖f x‖ * ‖g z‖) * d.m
      = ‖(A - B) x z * A' x z + B x z * (A' - B') x z‖ * (‖f x‖ * ‖g z‖) /
        (Real.sqrt (d.mass x) * Real.sqrt (d.mass z)) := by
        field_simp
    _ ≤ (‖(A - B) x z‖ * ‖A' x z‖ + ‖B x z‖ * ‖(A' - B') x z‖) * (‖f x‖ * ‖g z‖) /
        (Real.sqrt (d.mass x) * Real.sqrt (d.mass z)) := by gcongr
    _ = _ := by ring

/-- The block bound of a difference of entrywise products, behind (10.19) and
(10.20): if `N_xz = (A_xzA'_xz − B_xzB'_xz)/(𝔪a_xa_z)`, `√hs(B), √hs(B') ≤ U`,
`√hs(A − B) ≤ a₁U`, `√hs(A' − B') ≤ a₂U` with `U = √(𝔪B_c p‖f‖₂‖g‖₂)` and `a₂ ≤ 1`, then
`‖P_I N P_J‖ ≤ (2a₁ + a₂)B_c p`. -/
theorem rootFixed_block_gen (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (U V : Finset (Site l)) (N A A' B B' : Matrix (Site l) (Site l) ℂ) (P Bc a₁ a₂ : ℝ)
    (hP : 0 ≤ P) (hBc : 0 ≤ Bc) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₂1 : a₂ ≤ 1)
    (hN : ∀ x z, N x z = (A x z * A' x z - B x z * B' x z) /
      ((d.m * (Real.sqrt (d.mass x) * Real.sqrt (d.mass z)) : ℝ) : ℂ))
    (hB : ∀ f g : Site l → ℂ, (∀ a ∉ U, f a = 0) → (∀ a ∉ V, g a = 0) →
      Real.sqrt (rootFixed_hs d.mass f B g) ≤
        Real.sqrt (d.m * Bc * P * (Real.sqrt (l2sq f) * Real.sqrt (l2sq g))))
    (hB' : ∀ f g : Site l → ℂ, (∀ a ∉ U, f a = 0) → (∀ a ∉ V, g a = 0) →
      Real.sqrt (rootFixed_hs d.mass f B' g) ≤
        Real.sqrt (d.m * Bc * P * (Real.sqrt (l2sq f) * Real.sqrt (l2sq g))))
    (hX : ∀ f g : Site l → ℂ, (∀ a ∉ U, f a = 0) → (∀ a ∉ V, g a = 0) →
      Real.sqrt (rootFixed_hs d.mass f (A - B) g) ≤
        a₁ * Real.sqrt (d.m * Bc * P * (Real.sqrt (l2sq f) * Real.sqrt (l2sq g))))
    (hX' : ∀ f g : Site l → ℂ, (∀ a ∉ U, f a = 0) → (∀ a ∉ V, g a = 0) →
      Real.sqrt (rootFixed_hs d.mass f (A' - B') g) ≤
        a₂ * Real.sqrt (d.m * Bc * P * (Real.sqrt (l2sq f) * Real.sqrt (l2sq g)))) :
    OpNormLe (projOn U * N * projOn V) ((2 * a₁ + a₂) * Bc * P) := by
  refine transferSquares_op_of_pair _ _ (by positivity) fun u g => ?_
  rw [transferSquares_block_sum]
  set f' := projOn U *ᵥ u
  set g' := projOn V *ᵥ g
  have hf' : ∀ a ∉ U, f' a = 0 := fun a ha => by simp [f', transferSquares_proj_apply, ha]
  have hg' : ∀ a ∉ V, g' a = 0 := fun a ha => by simp [g', transferSquares_proj_apply, ha]
  have hfu : Real.sqrt (l2sq f') ≤ Real.sqrt (l2sq u) := Real.sqrt_le_sqrt (by
    unfold l2sq
    refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [f', transferSquares_proj_apply]
    split_ifs <;> simp)
  have hgg : Real.sqrt (l2sq g') ≤ Real.sqrt (l2sq g) := Real.sqrt_le_sqrt (by
    unfold l2sq
    refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [g', transferSquares_proj_apply]
    split_ifs <;> simp)
  set W := Real.sqrt (d.m * Bc * P * (Real.sqrt (l2sq f') * Real.sqrt (l2sq g'))) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hW2 : W ^ 2 = d.m * Bc * P * (Real.sqrt (l2sq f') * Real.sqrt (l2sq g')) :=
    Real.sq_sqrt (by positivity)
  have hA' : Real.sqrt (rootFixed_hs d.mass f' A' g') ≤ 2 * W := by
    have h1 := rootFixed_hs_add d.mass f' g' B' (A' - B')
    rw [add_sub_cancel] at h1
    have := hB' f' g' hf' hg'
    have := hX' f' g' hf' hg'
    nlinarith
  have e : ∑ a, ∑ b, N a b * (f' a * g' b) = ∑ x, ∑ z, (A x z * A' x z - B x z * B' x z) /
      ((d.m * (Real.sqrt (d.mass x) * Real.sqrt (d.mass z)) : ℝ) : ℂ) * (f' x * g' z) := by
    simp only [hN]
  rw [e]
  refine (rootFixed_pair_core d hm hc f' g' A A' B B').trans ?_
  have hXb := hX f' g' hf' hg'
  have hBb := hB f' g' hf' hg'
  have hXb' := hX' f' g' hf' hg'
  have h0X := Real.sqrt_nonneg (rootFixed_hs d.mass f' (A - B) g')
  have h0B := Real.sqrt_nonneg (rootFixed_hs d.mass f' B g')
  have h0A := Real.sqrt_nonneg (rootFixed_hs d.mass f' A' g')
  have h0X' := Real.sqrt_nonneg (rootFixed_hs d.mass f' (A' - B') g')
  rw [div_le_iff₀ hm]
  calc Real.sqrt (rootFixed_hs d.mass f' (A - B) g') * Real.sqrt (rootFixed_hs d.mass f' A' g') +
        Real.sqrt (rootFixed_hs d.mass f' B g') * Real.sqrt (rootFixed_hs d.mass f' (A' - B') g')
      ≤ a₁ * W * (2 * W) + W * (a₂ * W) := add_le_add (mul_le_mul hXb hA' h0A (by positivity))
        (mul_le_mul hBb hXb' h0X' hW0)
    _ = (2 * a₁ + a₂) * W ^ 2 := by ring
    _ = (2 * a₁ + a₂) * Bc * P * (Real.sqrt (l2sq f') * Real.sqrt (l2sq g')) * d.m := by
        rw [hW2]; ring
    _ ≤ (2 * a₁ + a₂) * Bc * P * (Real.sqrt (l2sq u) * Real.sqrt (l2sq g)) * d.m := by
        gcongr
    _ = _ := by ring

end Squares

end Anderson2D.Return
