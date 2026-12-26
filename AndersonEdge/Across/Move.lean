module

public import AndersonEdge.Across.Events
public import AndersonEdge.Mesh.Derived

/-!
# Passage of the two events to the finer mesh

§68.1 [ss:lower:1]: on the event of (8.2) [disp:proxy:2] the conditions (68.2) [disp:lower:1] and
(68.3) [disp:lower:2] pass from the coarser mesh to the finer one with the same `u`, and the
probabilities are compared through the common Gaussians of the pieces.
-/

@[expose] public section

open MeasureTheory Matrix Anderson2D.Grid
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Sums of squares, §68.1 [ss:lower:1] -/

/-- The triangle inequality on a set of indices, used with (68.2) [disp:lower:1]. -/
private theorem move_sqrt_add {α : Type*} (F : Finset α) (f g : α → ℂ) :
    √(∑ x ∈ F, ‖f x + g x‖ ^ 2) ≤ √(∑ x ∈ F, ‖f x‖ ^ 2) + √(∑ x ∈ F, ‖g x‖ ^ 2) := by
  have h : ∀ u : α → ℂ, ‖(WithLp.toLp 2 fun x : F => u x : EuclideanSpace ℂ F)‖ =
      √(∑ x ∈ F, ‖u x‖ ^ 2) := fun u => by
    rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort F]
  have h1 := norm_add_le (WithLp.toLp 2 fun x : F => f x : EuclideanSpace ℂ F)
    (WithLp.toLp 2 fun x : F => g x)
  have h2 := h fun x => f x + g x
  rw [h f, h g] at h1
  exact h2.symm.trans_le h1

/-- A sum of nonnegative terms over a union is at most the sum of the two sums. -/
private theorem move_union {α : Type*} [DecidableEq α] (A B : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  linarith [Finset.sum_nonneg (s := A ∩ B) fun x _ => hf x]

/-- The square of the Euclidean norm as a product with the conjugate vector. -/
private theorem move_dot {α : Type*} [Fintype α] (v : α → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _

/-- A matrix with `J* J = 1` keeps the sum of squares, used for `J_N` of §8.1 [ss:proxy:1]. -/
private theorem move_iso_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {J : Matrix m n ℂ} (hJ : J.conjTranspose * J = 1) (w : n → ℂ) :
    ∑ i, ‖(J *ᵥ w) i‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← move_dot, ← move_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]

/-- The adjoint of such a matrix does not increase the sum of squares. -/
private theorem move_adj_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {J : Matrix m n ℂ} (hJ : J.conjTranspose * J = 1) (f : m → ℂ) :
    ∑ x, ‖(J.conjTranspose *ᵥ f) x‖ ^ 2 ≤ ∑ i, ‖f i‖ ^ 2 := by
  obtain ⟨b, hb⟩ : ∃ b, b = J.conjTranspose *ᵥ f := ⟨_, rfl⟩
  have hb' : star b = star f ᵥ* J := by
    rw [hb, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have h1 : star f ⬝ᵥ (J *ᵥ b) = star b ⬝ᵥ b := by
    rw [Matrix.dotProduct_mulVec, ← hb']
  have h2 : star (J *ᵥ b) ⬝ᵥ f = star b ⬝ᵥ b := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← hb]
  have h3 : star (J *ᵥ b) ⬝ᵥ (J *ᵥ b) = star b ⬝ᵥ b := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hJ,
      Matrix.one_mulVec]
  have h4 : star (f - J *ᵥ b) ⬝ᵥ (f - J *ᵥ b) = star f ⬝ᵥ f - star b ⬝ᵥ b := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3]
    ring
  rw [move_dot, move_dot, move_dot, ← Complex.ofReal_sub] at h4
  have h5 := Complex.ofReal_injective h4
  have h6 : (0 : ℝ) ≤ ∑ i, ‖(f - J *ᵥ b) i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hb]
  linarith

/-- The norm on all indices bounds the sums of squares, used with (8.2) [disp:proxy:2]. -/
private theorem move_op_sq {k : Type*} [Fintype k] [DecidableEq k] (G : Matrix k k ℂ)
    (v : k → ℂ) : √(∑ x, ‖(G *ᵥ v) x‖ ^ 2) ≤
      opOn G Finset.univ Finset.univ * √(∑ y, ‖v y‖ ^ 2) := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (G.submatrix (fun x : (Finset.univ : Finset k) => (x : k))
      fun y : (Finset.univ : Finset k) => (y : k)))).le_opNorm
      (WithLp.toLp 2 fun y : (Finset.univ : Finset k) => v y)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  have e1 : ∀ x, (G *ᵥ v) x = ∑ y : (Finset.univ : Finset k), G x y * v y := fun x =>
    (Finset.sum_coe_sort Finset.univ fun y => G x y * v y).symm
  rw [← Finset.sum_coe_sort Finset.univ fun x => ‖(G *ᵥ v) x‖ ^ 2,
    ← Finset.sum_coe_sort Finset.univ fun y => ‖v y‖ ^ 2]
  simp only [e1]
  exact h

/-- The sum of squares after a multiplication by a nonnegative number. -/
private theorem move_scale {α : Type*} (F : Finset α) {t : ℝ} (ht : 0 ≤ t) (g : α → ℂ) :
    ∑ x ∈ F, ‖(t : ℂ) * g x‖ ^ 2 = t ^ 2 * ∑ x ∈ F, ‖g x‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, mul_pow]

/-! ### The common pieces, §8.1 [ss:proxy:1] -/

section Pieces

variable {ι : Type*} [Fintype ι] {N N' : ℕ} [NeZero N] [NeZero N']

omit [Fintype ι] in
/-- The entries of `J_N w` on the pieces, §8.1 [ss:proxy:1]. -/
private theorem move_piece (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (w : Site N → ℂ) (i : ι) :
    (meshIso S c *ᵥ w) i = ((N * √(pieceArea S i) : ℝ) : ℂ) * w (c i) := by
  simp only [Matrix.mulVec, dotProduct, meshIso, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The sum of squares on a set of sites is that of `J_N w` on the pieces of positive area in these
cells, §68.1 [ss:lower:1]. -/
private theorem move_restrict {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} (hS : IsPieces S)
    (hc : IsRefined N S c) (F : Finset (Site N)) (w : Site N → ℂ) :
    ∑ x ∈ F, ‖w x‖ ^ 2 =
      ∑ i with c i ∈ F ∧ pieceArea S i ≠ 0, ‖(meshIso S c *ᵥ w) i‖ ^ 2 := by
  have h := move_iso_sq (meshIso_isometry hS hc) fun x => if x ∈ F then w x else 0
  have h1 : ∑ x, ‖if x ∈ F then w x else 0‖ ^ 2 = ∑ x ∈ F, ‖w x‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ => show ‖if x ∈ F then w x else 0‖ ^ 2 =
      if x ∈ F then ‖w x‖ ^ 2 else 0 by split_ifs <;> simp, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [← h1, ← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [move_piece, move_piece]
  by_cases ha : pieceArea S i = 0
  · simp [ha]
  by_cases hF : c i ∈ F <;> simp [ha, hF]

/-- If `J_N w = J_{N'} v + e`, then the norm of `w` on `F` is at most that of `v` on the cells that
meet those of `F`, plus that of `e`; used for (68.2) [disp:lower:1] and (68.3) [disp:lower:2]. -/
private theorem move_transfer {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'}
    (hS : IsPieces S) (hc : IsRefined N S c) (hc' : IsRefined N' S c') {w : Site N → ℂ}
    {v : Site N' → ℂ} {e : ι → ℂ} {δ : ℝ} (heq : meshIso S c *ᵥ w = meshIso S c' *ᵥ v + e)
    (he : √(∑ i, ‖e i‖ ^ 2) ≤ δ) {F : Finset (Site N)} {F' : Finset (Site N')}
    (hF : ∀ i, (S i).Nonempty → c i ∈ F → c' i ∈ F') :
    √(∑ x ∈ F, ‖w x‖ ^ 2) ≤ √(∑ y ∈ F', ‖v y‖ ^ 2) + δ := by
  rw [move_restrict hS hc F w]
  simp only [heq, Pi.add_apply]
  refine (move_sqrt_add _ _ _).trans
    (add_le_add (Real.sqrt_le_sqrt ?_) ((Real.sqrt_le_sqrt ?_).trans he))
  · rw [move_restrict hS hc' F' v]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => sq_nonneg _
    rw [Finset.mem_filter] at hi ⊢
    have hne : (S i).Nonempty :=
      Set.ne_empty_iff_nonempty.1 fun h => hi.2.2 (by simp [pieceArea, h])
    exact ⟨hi.1, hF i hne hi.2.1, hi.2.2⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- The two lifted matrices differ from each other on `a` by the lifted difference, used with (8.2)
[disp:proxy:2]. -/
private theorem move_split (S : ι → Set (ℝ × ℝ)) (c : ι → Site N) (c' : ι → Site N')
    (M : Matrix (Site N) (Site N) ℂ) (M' : Matrix (Site N') (Site N') ℂ) (a : ι → ℂ) :
    meshIso S c *ᵥ (M *ᵥ ((meshIso S c).conjTranspose *ᵥ a)) =
      meshIso S c' *ᵥ (M' *ᵥ ((meshIso S c').conjTranspose *ᵥ a)) +
        (meshLift S c M - meshLift S c' M') *ᵥ a := by
  simp only [meshLift, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  abel

end Pieces

/-- The rows of `K - iζ` with the matrix of §8.1 [ss:proxy:1] are those of the matrix `K` of (68.2)
[disp:lower:1]. -/
private theorem move_row {l : ℕ} [NeZero l] (h u ζ : ℝ) (V : Site l → ℝ) (w : Site l → ℂ)
    (x : Site l) :
    ((meshK h u V - (ζ * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ w) x =
      (scaledK 1 h u V *ᵥ w) x - (ζ * Complex.I) * w x := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  simp only [scaledK, meshK, invDisorder]

/-! ### The cells of the two meshes, §68.1 [ss:lower:1] -/

section Cells

variable {N N' : ℕ} [NeZero N] [NeZero N']

/-- A representative of the periodic distance. -/
private theorem move_rep (x z : ZMod N) :
    ∃ d : ℤ, x = z + (d : ZMod N) ∧ |d| = cyclicDist x z := by
  rcases le_total (x - z).val (z - x).val with h | h
  · refine ⟨(x - z).val, ?_, ?_⟩
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
    · rw [cyclicDist, min_eq_left h, Nat.abs_cast]
  · refine ⟨-(z - x).val, ?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_sub, add_sub_cancel]
    · rw [cyclicDist, min_eq_right h, abs_neg, Nat.abs_cast]

/-- The periodic distance is at most half of the side. -/
private theorem move_half (x z : ZMod N) : 2 * cyclicDist x z ≤ N := by
  unfold cyclicDist
  by_cases h : x - z = 0
  · rw [h, ZMod.val_zero, Nat.zero_min]
    exact Nat.zero_le _
  · have h1 : (z - x).val = N - (x - z).val := by
      rw [← neg_sub x z, ZMod.neg_val, ite_eq_right h]
    have h2 := ZMod.val_lt (x - z)
    omega

omit [NeZero N] in
/-- A shift by an integer of size at most `n` is within distance `n`. -/
private theorem move_cyc (b : ZMod N) (e : ℤ) {n : ℕ} (he : |e| ≤ n) :
    cyclicDist (b + (e : ZMod N)) b ≤ n := by
  unfold cyclicDist
  obtain ⟨h1, h2⟩ := abs_le.1 he
  rcases le_total 0 e with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    refine (min_le_left _ _).trans ?_
    rw [add_sub_cancel_left, Int.cast_natCast, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = -k := ⟨(-e).toNat, by omega⟩
    refine (min_le_right _ _).trans ?_
    rw [Int.cast_neg, Int.cast_natCast, sub_add_cancel_left, neg_neg, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

/-- In one coordinate, the coarse cells that meet the fine cells within scaled distance `25` of a
site lie in two coarse intervals of scaled radius `25`, used with (68.2) [disp:lower:1]. -/
private theorem move_run {h h' : ℝ} (hh : 0 < h) (hle : h ≤ h') (hh' : h' ≤ 1)
    (hside : |(N : ℝ) * h - N' * h'| ≤ h') {r : ℕ} (hr : h * r ≤ 25) (z : ZMod N) :
    ∃ a : Fin 2 → ZMod N', ∀ (x : ZMod N) (y : ZMod N') (t : ℝ), cyclicDist x z ≤ r →
      t ∈ Set.Ico ((x.val : ℝ) / N) ((x.val + 1) / N) →
      t ∈ Set.Ico ((y.val : ℝ) / N') ((y.val + 1) / N') →
      ∃ j, cyclicDist y (a j) ≤ ⌊25 / h'⌋₊ := by
  have h'0 : 0 < h' := hh.trans_le hle
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN' : (0 : ℝ) < N' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N')
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌊25 / h'⌋₊ := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, r₀ = min r (N / 2) := ⟨_, rfl⟩
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, m₀ = ⌊(N' : ℝ) * (((z.val : ℝ) - r₀) / N)⌋ := ⟨_, rfl⟩
  have hr1 : h * r₀ ≤ 25 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hr₀.le.trans (min_le_left _ _)) hh.le).trans hr
  have hr2 : 2 * (r₀ : ℝ) ≤ N := by
    have : 2 * r₀ ≤ N := by omega
    exact_mod_cast this
  have hwidth : (N' : ℝ) * (2 * r₀ + 1) / N < 4 * s + 1 := by
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 25 / h' := ⟨_, rfl⟩
    have hqh : q * h' = 25 := by rw [hq]; exact div_mul_cancel₀ _ h'0.ne'
    have hq25 : 25 ≤ q := by rw [hq, le_div_iff₀ h'0]; linarith
    have hqs : q < s + 1 := by rw [hq, hs]; exact Nat.lt_floor_add_one _
    have h1 : (N' : ℝ) * h' ≤ N * h + h' := by linarith [(abs_le.1 hside).1]
    have h2 : (N' : ℝ) * h' * (2 * r₀ + 1) ≤ (N * h + h') * (2 * r₀ + 1) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (N : ℝ) * (h * (2 * r₀ + 1)) ≤ N * (50 + h') :=
      mul_le_mul_of_nonneg_left (by linarith) hN.le
    have h4 : h' * (2 * (r₀ : ℝ) + 1) ≤ h' * (2 * N) :=
      mul_le_mul_of_nonneg_left (by linarith) h'0.le
    have h5 : (N' : ℝ) * (2 * r₀ + 1) * h' ≤ (N * (2 * q + 3)) * h' := by
      have e : (N * (2 * q + 3)) * h' = N * (50 + 3 * h') := by
        linear_combination (2 * (N : ℝ)) * hqh
      rw [e]
      linarith
    have h6 := le_of_mul_le_mul_right h5 h'0
    rw [div_lt_iff₀ hN]
    calc (N' : ℝ) * (2 * r₀ + 1) ≤ N * (2 * q + 3) := h6
      _ < N * (4 * s + 1) := mul_lt_mul_of_pos_left (by linarith) hN
      _ = (4 * s + 1) * N := mul_comm _ _
  refine ⟨![((m₀ + s : ℤ) : ZMod N'), ((m₀ + 3 * s + 1 : ℤ) : ZMod N')],
    fun x y t hx hxt hyt => ?_⟩
  rw [← hs]
  obtain ⟨d, hd, hdx⟩ := move_rep x z
  have hdr : |d| ≤ (r₀ : ℤ) := by
    have h1 := move_half x z
    have h2 : cyclicDist x z ≤ r₀ := by omega
    rw [hdx]
    exact_mod_cast h2
  obtain ⟨k, hk⟩ : (N : ℤ) ∣ (x.val : ℤ) - (z.val + d) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hd, sub_self]
  have hkr : (x.val : ℝ) = z.val + d + N * k := by
    have : (x.val : ℤ) = z.val + d + N * k := by omega
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (y.val : ℤ) - N' * k := ⟨_, rfl⟩
  have hmy : (m : ZMod N') = y := by
    rw [hm]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, sub_zero]
  have hmr : (m : ℝ) = y.val - N' * k := by rw [hm]; push_cast; ring
  obtain ⟨x1, x2⟩ := hxt
  obtain ⟨y1, y2⟩ := hyt
  rw [div_le_iff₀ hN] at x1
  rw [lt_div_iff₀ hN] at x2
  rw [div_le_iff₀ hN'] at y1
  rw [lt_div_iff₀ hN'] at y2
  have hd1 : -(r₀ : ℝ) ≤ d := by exact_mod_cast (abs_le.1 hdr).1
  have hd2 : (d : ℝ) ≤ r₀ := by exact_mod_cast (abs_le.1 hdr).2
  have ht1 : ((z.val : ℝ) - r₀) / N ≤ t - k := by
    rw [div_le_iff₀ hN]
    linarith
  have ht2 : t - k < ((z.val : ℝ) + r₀ + 1) / N := by
    rw [lt_div_iff₀ hN]
    linarith
  have hm1 : (m : ℝ) ≤ N' * (t - k) := by rw [hmr]; linarith
  have hm2 : N' * (t - k) < (m : ℝ) + 1 := by rw [hmr]; linarith
  have hlo : (N' : ℝ) * (((z.val : ℝ) - r₀) / N) ≤ N' * (t - k) :=
    mul_le_mul_of_nonneg_left ht1 hN'.le
  have hhi : N' * (t - k) < N' * (((z.val : ℝ) - r₀) / N) + N' * (2 * r₀ + 1) / N := by
    refine (mul_lt_mul_of_pos_left ht2 hN').trans_eq ?_
    ring
  have hfl1 : (m₀ : ℝ) ≤ N' * (((z.val : ℝ) - r₀) / N) := by rw [hm₀]; exact Int.floor_le _
  have hfl2 : N' * (((z.val : ℝ) - r₀) / N) < m₀ + 1 := by
    rw [hm₀]; exact Int.lt_floor_add_one _
  have hlow : m₀ ≤ m := by
    have : (m₀ : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  have hup : m ≤ m₀ + 4 * s + 1 := by
    have : (m : ℝ) < ((m₀ + 4 * s + 2 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  by_cases hcase : m - m₀ ≤ 2 * s
  · refine ⟨0, ?_⟩
    have e : y = ((m₀ + s : ℤ) : ZMod N') + ((m - m₀ - s : ℤ) : ZMod N') := by
      rw [← hmy, ← Int.cast_add]
      exact congrArg _ (by ring)
    rw [e, Matrix.cons_val_zero]
    have hb : |m - m₀ - (s : ℤ)| ≤ (s : ℤ) := abs_le.2 ⟨by omega, by omega⟩
    exact move_cyc _ _ hb
  · refine ⟨1, ?_⟩
    have e : y = ((m₀ + 3 * s + 1 : ℤ) : ZMod N') + ((m - m₀ - 3 * s - 1 : ℤ) : ZMod N') := by
      rw [← hmy, ← Int.cast_add]
      exact congrArg _ (by ring)
    rw [e, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hb : |m - m₀ - 3 * (s : ℤ) - 1| ≤ (s : ℤ) := abs_le.2 ⟨by omega, by omega⟩
    exact move_cyc _ _ hb

/-- The scaled distances to the origin of two cells with a common point differ by at most `5/2`,
used with (68.3) [disp:lower:2]. -/
private theorem move_dist {h h' : ℝ} (hh : 0 < h) (hle : h ≤ h') (hh' : h' ≤ 1)
    (hside : |(N : ℝ) * h - N' * h'| ≤ h') {x : ZMod N} {y : ZMod N'} {t : ℝ}
    (hx : t ∈ Set.Ico ((x.val : ℝ) / N) ((x.val + 1) / N))
    (hy : t ∈ Set.Ico ((y.val : ℝ) / N') ((y.val + 1) / N')) :
    h * cyclicDist x 0 ≤ h' * cyclicDist y 0 + 5 / 2 := by
  have h'0 : 0 < h' := hh.trans_le hle
  have key : ∀ (L : ℕ) [NeZero L] (a : ZMod L),
      t ∈ Set.Ico ((a.val : ℝ) / L) ((a.val + 1) / L) →
        |(cyclicDist a 0 : ℝ) - L * min t (1 - t)| ≤ 1 := by
    intro L _ a ha
    have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    have e : cyclicDist a 0 = min a.val (L - a.val) := by
      rw [cyclicDist, sub_zero, zero_sub, ZMod.neg_val]
      split_ifs with h0
      · simp [h0]
      · rfl
    obtain ⟨a1, a2⟩ := ha
    rw [div_le_iff₀ hL] at a1
    rw [lt_div_iff₀ hL] at a2
    rw [e, Nat.cast_min, Nat.cast_sub (ZMod.val_lt a).le, mul_min_of_nonneg _ _ hL.le]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  have k1 := (abs_le.1 (key N x hx)).2
  have k2 := (abs_le.1 (key N' y hy)).1
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN' : (0 : ℝ) < N' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N')
  have ht0 : 0 ≤ t := le_trans (by positivity) hx.1
  have ht1 : t < 1 := hx.2.trans_le
    ((div_le_one hN).2 (by exact_mod_cast ZMod.val_lt x))
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min t (1 - t) := ⟨_, rfl⟩
  rw [← hm] at k1 k2
  have hm0 : 0 ≤ m := by rw [hm]; exact le_min ht0 (by linarith)
  have hm1 : m ≤ 1 / 2 := by
    rw [hm]
    rcases le_total t (1 - t) with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]; linarith
  have a1 : h * cyclicDist x 0 ≤ h * (N * m + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hh.le
  have a2 : h' * (N' * m - 1) ≤ h' * cyclicDist y 0 :=
    mul_le_mul_of_nonneg_left (by linarith) h'0.le
  have a3 : ((N : ℝ) * h - N' * h') * m ≤ h' * (1 / 2) :=
    (mul_le_mul_of_nonneg_right (abs_le.1 hside).2 hm0).trans
      (mul_le_mul_of_nonneg_left hm1 h'0.le)
  nlinarith

end Cells

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N N' : ℕ} [NeZero N] [NeZero N']

/-- (68.2) [disp:lower:1] on the finer mesh: the cells of a ball of scaled radius `25` meet cells of
four coarse balls of the same scaled radius. -/
theorem square_move {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} (hS : IsPieces S)
    (hc : IsRefined N S c) (hc' : IsRefined N' S c') {h h' u ε δ ζ B : ℝ} (hh : 0 < h)
    (hle : h ≤ h') (hh' : h' ≤ 1) (hside : |N * h - N' * h'| ≤ h')
    (hζ : 0 < ζ) (hB : 0 ≤ B) {g : ι → ℝ} (hg : MeshClose S c c' h h' u ε δ g)
    (hs : SquareBound h' u ζ B (meshField S c' g)) :
    SquareBound h u ζ (2 * B + ε) (meshField S c g) := by
  intro z r hr w
  have h'0 : 0 < h' := hh.trans_le hle
  obtain ⟨hz, hz', hop⟩ := meshDiff_imag_le hS hc hc' hg.fst hg.snd ζ
  have hE := hop.trans hg.op
  have hε : 0 ≤ ε := (norm_nonneg _).trans hE
  obtain ⟨a, ha⟩ : ∃ a, a = (meshK h u (meshField S c g) -
      (ζ * Complex.I) • (1 : Matrix (Site N) (Site N) ℂ)) *ᵥ w := ⟨_, rfl⟩
  have hrhs : ∑ x, ‖(scaledK 1 h u (meshField S c g) *ᵥ w) x - (ζ * Complex.I) * w x‖ ^ 2 =
      ∑ x, ‖a x‖ ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [ha, move_row]
  rw [hrhs]
  have heq := move_split S c c' (meshK h u (meshField S c g) - (ζ * Complex.I) • 1)⁻¹
    (meshK h' u (meshField S c' g) - (ζ * Complex.I) • 1)⁻¹ (meshIso S c *ᵥ a)
  have hinv : (meshK h u (meshField S c g) - (ζ * Complex.I) • 1)⁻¹ *ᵥ
      ((meshIso S c).conjTranspose *ᵥ (meshIso S c *ᵥ a)) = w := by
    rw [Matrix.mulVec_mulVec a, meshIso_isometry hS hc, Matrix.one_mulVec, ha,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hz, Matrix.one_mulVec]
  rw [hinv] at heq
  obtain ⟨b, hb⟩ : ∃ b, b = (meshIso S c').conjTranspose *ᵥ (meshIso S c *ᵥ a) := ⟨_, rfl⟩
  rw [← hb] at heq
  obtain ⟨v, hv⟩ : ∃ v, v = (meshK h' u (meshField S c' g) - (ζ * Complex.I) • 1)⁻¹ *ᵥ b :=
    ⟨_, rfl⟩
  rw [← hv] at heq
  have ha₁ : ∑ i, ‖(meshIso S c *ᵥ a) i‖ ^ 2 = ∑ x, ‖a x‖ ^ 2 :=
    move_iso_sq (meshIso_isometry hS hc) a
  have he : √(∑ i, ‖((meshLift S c (meshK h u (meshField S c g) - (ζ * Complex.I) • 1)⁻¹ -
      meshLift S c' (meshK h' u (meshField S c' g) - (ζ * Complex.I) • 1)⁻¹) *ᵥ
        (meshIso S c *ᵥ a)) i‖ ^ 2) ≤ ε * √(∑ x, ‖a x‖ ^ 2) := by
    refine (move_op_sq _ _).trans ?_
    rw [ha₁]
    exact mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg _)
  have hKv : (meshK h' u (meshField S c' g) - (ζ * Complex.I) • 1) *ᵥ v = b := by
    rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hz', Matrix.one_mulVec]
  have hbn : ∑ y, ‖b y‖ ^ 2 ≤ ∑ x, ‖a x‖ ^ 2 := by
    rw [hb, ← ha₁]
    exact move_adj_sq (meshIso_isometry hS hc') _
  obtain ⟨s, hs'⟩ : ∃ s : ℕ, s = ⌊25 / h'⌋₊ := ⟨_, rfl⟩
  have hs25 : h' * s ≤ 25 := by
    have h1 : (s : ℝ) ≤ 25 / h' := by rw [hs']; exact Nat.floor_le (by positivity)
    rw [le_div_iff₀ h'0] at h1
    linarith
  have hball : ∀ y₀ : Site N', ∑ y ∈ tball y₀ s, ‖v y‖ ^ 2 ≤ B ^ 2 * ∑ x, ‖a x‖ ^ 2 := by
    intro y₀
    refine (hs y₀ s hs25 v).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg B))
    refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ => ?_) hbn
    rw [← move_row, hKv]
  obtain ⟨α, hα⟩ := move_run (N' := N') hh hle hh' hside hr z.1
  obtain ⟨β, hβ⟩ := move_run (N' := N') hh hle hh' hside hr z.2
  rw [← hs'] at hα hβ
  have hcover : ∀ i, (S i).Nonempty → c i ∈ tball z r → c' i ∈
      tball (α 0, β 0) s ∪ tball (α 0, β 1) s ∪
        (tball (α 1, β 0) s ∪ tball (α 1, β 1) s) := by
    rintro i ⟨p, hp⟩ hi
    have hci := (Finset.mem_filter.1 hi).2
    obtain ⟨j, hj⟩ := hα (c i).1 (c' i).1 p.1 ((le_max_left _ _).trans hci) (hc i hp).1
      (hc' i hp).1
    obtain ⟨k, hk⟩ := hβ (c i).2 (c' i).2 p.2 ((le_max_right _ _).trans hci) (hc i hp).2
      (hc' i hp).2
    have hmem : c' i ∈ tball (α j, β k) s :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le hj hk⟩
    simp only [Finset.mem_union]
    fin_cases j <;> fin_cases k
    · exact Or.inl (Or.inl hmem)
    · exact Or.inl (Or.inr hmem)
    · exact Or.inr (Or.inl hmem)
    · exact Or.inr (Or.inr hmem)
  have htr := move_transfer hS hc hc' heq he hcover
  have hfour : ∑ y ∈ tball (α 0, β 0) s ∪ tball (α 0, β 1) s ∪
      (tball (α 1, β 0) s ∪ tball (α 1, β 1) s), ‖v y‖ ^ 2 ≤
        (2 * B) ^ 2 * ∑ x, ‖a x‖ ^ 2 := by
    have hn : ∀ y, 0 ≤ ‖v y‖ ^ 2 := fun _ => sq_nonneg _
    have u1 := move_union (tball (α 0, β 0) s ∪ tball (α 0, β 1) s)
      (tball (α 1, β 0) s ∪ tball (α 1, β 1) s) hn
    have u2 := move_union (tball (α 0, β 0) s) (tball (α 0, β 1) s) hn
    have u3 := move_union (tball (α 1, β 0) s) (tball (α 1, β 1) s) hn
    linarith [hball (α 0, β 0), hball (α 0, β 1), hball (α 1, β 0), hball (α 1, β 1)]
  have hA : 0 ≤ ∑ x, ‖a x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : √(∑ x ∈ tball z r, ‖w x‖ ^ 2) ≤ (2 * B + ε) * √(∑ x, ‖a x‖ ^ 2) := by
    refine htr.trans ?_
    rw [add_mul]
    refine add_le_add (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) le_rfl
    rw [mul_pow, Real.sq_sqrt hA]
    exact hfour
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rwa [mul_pow, Real.sq_sqrt hA,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h3

/-- (68.3) [disp:lower:2] on the finer mesh: the fine vector is the fine resolvent applied to the
coarse residual, and the far region loses at most `5` in scaled distance. -/
theorem null_move {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} (hS : IsPieces S)
    (hc : IsRefined N S c) (hc' : IsRefined N' S c') {h h' u ε δ ζ ε₁ ε₂ n : ℝ} (hh : 0 < h)
    (hle : h ≤ h') (hh' : h' ≤ 1) (hside : |N * h - N' * h'| ≤ h')
    (hζ : 0 < ζ) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hs : ε * (ε₁ + ζ) ≤ 1 / 2) {g : ι → ℝ}
    (hg : MeshClose S c c' h h' u ε δ g)
    (hf : NearNull h' u ε₁ ε₂ n (meshField S c' g) 0) :
    NearNull h u (3 * (ε₁ + ζ)) (2 * (ε₂ + ε * (ε₁ + ζ))) (n + 5) (meshField S c g) 0 := by
  obtain ⟨hz, hz', hop⟩ := meshDiff_imag_le hS hc hc' hg.fst hg.snd ζ
  have hE := hop.trans hg.op
  have hε : 0 ≤ ε := (norm_nonneg _).trans hE
  obtain ⟨f₀, hf₀, hK₀, htail⟩ := hf
  obtain ⟨a, ha⟩ : ∃ a, a = (meshK h' u (meshField S c' g) -
      (ζ * Complex.I) • (1 : Matrix (Site N') (Site N') ℂ)) *ᵥ f₀ := ⟨_, rfl⟩
  have heq := move_split S c c' (meshK h u (meshField S c g) - (ζ * Complex.I) • 1)⁻¹
    (meshK h' u (meshField S c' g) - (ζ * Complex.I) • 1)⁻¹ (meshIso S c' *ᵥ a)
  have hinv : (meshK h' u (meshField S c' g) - (ζ * Complex.I) • 1)⁻¹ *ᵥ
      ((meshIso S c').conjTranspose *ᵥ (meshIso S c' *ᵥ a)) = f₀ := by
    rw [Matrix.mulVec_mulVec a, meshIso_isometry hS hc', Matrix.one_mulVec, ha,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hz', Matrix.one_mulVec]
  rw [hinv] at heq
  obtain ⟨b, hb⟩ : ∃ b, b = (meshIso S c).conjTranspose *ᵥ (meshIso S c' *ᵥ a) := ⟨_, rfl⟩
  rw [← hb] at heq
  obtain ⟨f₁, hf₁⟩ : ∃ f₁, f₁ = (meshK h u (meshField S c g) - (ζ * Complex.I) • 1)⁻¹ *ᵥ b :=
    ⟨_, rfl⟩
  rw [← hf₁] at heq
  have ha₁ : ∑ i, ‖(meshIso S c' *ᵥ a) i‖ ^ 2 = ∑ y, ‖a y‖ ^ 2 :=
    move_iso_sq (meshIso_isometry hS hc') a
  have hA : √(∑ y, ‖a y‖ ^ 2) ≤ ε₁ + ζ := by
    have e : ∀ y, a y = (scaledK 1 h' u (meshField S c' g) *ᵥ f₀) y +
        -((ζ * Complex.I) * f₀ y) := fun y => by rw [ha, move_row, sub_eq_add_neg]
    simp only [e]
    refine (move_sqrt_add _ _ _).trans (add_le_add (Real.sqrt_le_iff.2 ⟨hε₁, hK₀⟩) ?_)
    have h1 : ∑ y, ‖-((ζ * Complex.I) * f₀ y)‖ ^ 2 = ζ ^ 2 := by
      have h2 : ∀ y, ‖-((ζ * Complex.I) * f₀ y)‖ = ‖(ζ : ℂ) * f₀ y‖ := fun y => by
        rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
      simp only [h2]
      rw [move_scale _ hζ.le, hf₀, mul_one]
    rw [h1, Real.sqrt_sq hζ.le]
  obtain ⟨e, he'⟩ : ∃ e, e = (meshLift S c (meshK h u (meshField S c g) - (ζ * Complex.I) • 1)⁻¹ -
      meshLift S c' (meshK h' u (meshField S c' g) - (ζ * Complex.I) • 1)⁻¹) *ᵥ
        (meshIso S c' *ᵥ a) := ⟨_, rfl⟩
  rw [← he'] at heq
  have he : √(∑ i, ‖e i‖ ^ 2) ≤ ε * (ε₁ + ζ) := by
    rw [he']
    refine (move_op_sq _ _).trans ?_
    rw [ha₁]
    exact mul_le_mul hE hA (Real.sqrt_nonneg _) hε
  have hlow : 1 ≤ √(∑ x, ‖f₁ x‖ ^ 2) + ε * (ε₁ + ζ) := by
    have heq' : meshIso S c' *ᵥ f₀ = meshIso S c *ᵥ f₁ + -e := by
      rw [heq]
      abel
    have hne : √(∑ i, ‖(-e) i‖ ^ 2) ≤ ε * (ε₁ + ζ) := by
      simpa only [Pi.neg_apply, norm_neg] using he
    have h1 := move_transfer hS hc' hc heq' hne (F := Finset.univ) (F' := Finset.univ)
      fun _ _ _ => Finset.mem_univ _
    rwa [hf₀, Real.sqrt_one] at h1
  have hF1 : 0 ≤ ∑ x, ‖f₁ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨ν, hν⟩ : ∃ ν, ν = √(∑ x, ‖f₁ x‖ ^ 2) := ⟨_, rfl⟩
  have hν2 : 1 / 2 ≤ ν := by rw [hν]; linarith
  have hν0 : 0 < ν := by linarith
  have hνsq : ν ^ 2 = ∑ x, ‖f₁ x‖ ^ 2 := by rw [hν, Real.sq_sqrt hF1]
  have hνi : ν⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hν0 two_pos]
    linarith
  have hνi0 : 0 ≤ ν⁻¹ := inv_nonneg.2 hν0.le
  have hbn : √(∑ x, ‖b x‖ ^ 2) ≤ ε₁ + ζ := by
    refine (Real.sqrt_le_sqrt ?_).trans hA
    rw [hb, ← ha₁]
    exact move_adj_sq (meshIso_isometry hS hc) _
  have hKb : (meshK h u (meshField S c g) - (ζ * Complex.I) • 1) *ᵥ f₁ = b := by
    rw [hf₁, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hz, Matrix.one_mulVec]
  have hKf : √(∑ x, ‖(scaledK 1 h u (meshField S c g) *ᵥ f₁) x‖ ^ 2) ≤ ε₁ + ζ + ζ * ν := by
    have e1 : ∀ x, (scaledK 1 h u (meshField S c g) *ᵥ f₁) x =
        b x + (ζ * Complex.I) * f₁ x := fun x => by
      rw [← hKb, move_row, sub_add_cancel]
    simp only [e1]
    refine (move_sqrt_add _ _ _).trans (add_le_add hbn ?_)
    have h2 : ∀ x, ‖(ζ * Complex.I) * f₁ x‖ = ‖(ζ : ℂ) * f₁ x‖ := fun x => by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
    simp only [h2]
    rw [move_scale _ hζ.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hζ.le, ← hν]
  have hfar : √(∑ x with n + 5 ≤ h * torusDist x 0, ‖f₁ x‖ ^ 2) ≤ ε₂ + ε * (ε₁ + ζ) := by
    have hcover : ∀ i, (S i).Nonempty →
        c i ∈ Finset.univ.filter (fun x : Site N => n + 5 ≤ h * torusDist x 0) →
        c' i ∈ Finset.univ.filter (fun y : Site N' => n ≤ h' * torusDist y 0) := by
      rintro i ⟨p, hp⟩ hi
      have hci := (Finset.mem_filter.1 hi).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have d1 := move_dist hh hle hh' hside (hc i hp).1 (hc' i hp).1
      have d2 := move_dist hh hle hh' hside (hc i hp).2 (hc' i hp).2
      have h'0 : 0 ≤ h' := (hh.trans_le hle).le
      have d3 : h * torusDist (c i) 0 ≤ h' * torusDist (c' i) 0 + 5 / 2 := by
        rw [torusDist, torusDist, Nat.cast_max, mul_max_of_nonneg _ _ hh.le, Nat.cast_max,
          mul_max_of_nonneg _ _ h'0]
        exact max_le (d1.trans (add_le_add (le_max_left _ _) le_rfl))
          (d2.trans (add_le_add (le_max_right _ _) le_rfl))
      linarith
    refine (move_transfer hS hc hc' heq he hcover).trans (add_le_add ?_ le_rfl)
    exact Real.sqrt_le_iff.2 ⟨hε₂, htail⟩
  refine ⟨fun x => ((ν⁻¹ : ℝ) : ℂ) * f₁ x, ?_, ?_, ?_⟩
  · rw [move_scale _ hνi0, ← hνsq, ← mul_pow, inv_mul_cancel₀ hν0.ne', one_pow]
  · have e2 : ∀ x, (scaledK 1 h u (meshField S c g) *ᵥ fun y => ((ν⁻¹ : ℝ) : ℂ) * f₁ y) x =
        ((ν⁻¹ : ℝ) : ℂ) * (scaledK 1 h u (meshField S c g) *ᵥ f₁) x := fun x =>
      congrFun (Matrix.mulVec_smul (scaledK 1 h u (meshField S c g)) ((ν⁻¹ : ℝ) : ℂ) f₁) x
    simp only [e2]
    rw [move_scale _ hνi0]
    have hX : 0 ≤ ∑ x, ‖(scaledK 1 h u (meshField S c g) *ᵥ f₁) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ν⁻¹ * √(∑ x, ‖(scaledK 1 h u (meshField S c g) *ᵥ f₁) x‖ ^ 2) ≤
        3 * (ε₁ + ζ) := by
      refine (mul_le_mul_of_nonneg_left hKf hνi0).trans ?_
      have h2 : ν⁻¹ * (ε₁ + ζ + ζ * ν) = ν⁻¹ * (ε₁ + ζ) + ζ := by
        rw [mul_add, mul_comm ζ ν, inv_mul_cancel_left₀ hν0.ne']
      rw [h2]
      have h3 : ν⁻¹ * (ε₁ + ζ) ≤ 2 * (ε₁ + ζ) :=
        mul_le_mul_of_nonneg_right hνi (by linarith)
      linarith
    have h4 := pow_le_pow_left₀ (mul_nonneg hνi0 (Real.sqrt_nonneg _)) h1 2
    rwa [mul_pow, Real.sq_sqrt hX] at h4
  · rw [move_scale _ hνi0]
    have hX : 0 ≤ ∑ x with n + 5 ≤ h * torusDist x 0, ‖f₁ x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ν⁻¹ * √(∑ x with n + 5 ≤ h * torusDist x 0, ‖f₁ x‖ ^ 2) ≤
        2 * (ε₂ + ε * (ε₁ + ζ)) :=
      mul_le_mul hνi hfar (Real.sqrt_nonneg _) zero_le_two
    have h4 := pow_le_pow_left₀ (mul_nonneg hνi0 (Real.sqrt_nonneg _)) h1 2
    rwa [mul_pow, Real.sq_sqrt hX] at h4

omit [DecidableEq ι] in
/-- The comparison of the laws, §68.1 [ss:lower:1]: if outside the event `X` of the common Gaussians
the condition `G` of the coarser field implies the condition `F` of the finer field, then the
failure of `F` and the probability of `G` are bounded through the two laws. -/
theorem law_move {S : ι → Set (ℝ × ℝ)} {c : ι → Site N} {c' : ι → Site N'} (hS : IsPieces S)
    (hc : IsRefined N S c) (hc' : IsRefined N' S c') {F : (Site N → ℝ) → Prop}
    {G : (Site N' → ℝ) → Prop} (hF : MeasurableSet {V | F V}) (hG : MeasurableSet {V | G V})
    {X : Set (ι → ℝ)} (h : ∀ g ∉ X, G (meshField S c' g) → F (meshField S c g)) :
    noiseLaw N {V | ¬F V} ≤ noiseLaw N' {V | ¬G V} + stdGauss ι X ∧
      noiseLaw N' {V | G V} ≤ noiseLaw N {V | F V} + stdGauss ι X := by
  have h1 := meshField_measurePreserving hS hc
  have h2 := meshField_measurePreserving hS hc'
  constructor
  · rw [← h1.measure_preimage (s := {V | ¬F V}) hF.compl.nullMeasurableSet,
      ← h2.measure_preimage (s := {V | ¬G V}) hG.compl.nullMeasurableSet]
    refine (measure_mono fun g hg => ?_).trans (measure_union_le _ _)
    by_cases hX : g ∈ X
    · exact Or.inr hX
    · exact Or.inl fun hG' => hg (h g hX hG')
  · rw [← h1.measure_preimage (s := {V | F V}) hF.nullMeasurableSet,
      ← h2.measure_preimage (s := {V | G V}) hG.nullMeasurableSet]
    refine (measure_mono fun g hg => ?_).trans (measure_union_le _ _)
    by_cases hX : g ∈ X
    · exact Or.inr hX
    · exact Or.inl (h g hX hg)

end AndersonEdge
