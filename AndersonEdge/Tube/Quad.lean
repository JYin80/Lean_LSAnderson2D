module

public import AndersonEdge.Tube.Trunc

/-!
# The centred quadratic entries

The supremum `B₂` in the proof of Lemma 32 [tube:elim]: the tail of one entry, the simultaneous
tail, and the change under an increment of the array.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

section

variable {n : ℕ} [NeZero n]

/-! ### The frequencies of a band -/

omit [NeZero n] in
/-- A frequency whose band is at most `j` has `|q|_∞ < 2^{j+1}`, §73.1 [tube:fourier]. -/
private theorem quad_band_lt {q : Site n} {j : ℕ} (h : tubeBand q ≤ j) :
    lattice_shell q < 2 ^ (j + 1) :=
  (Nat.lt_pow_succ_log_self (by norm_num) _).trans_le (Nat.pow_le_pow_right (by norm_num) (by
    unfold tubeBand at h; omega))

/-- The number of frequencies with `|p|_∞ ≤ R` is at most `(2R + 1)^2`, §73.1
[tube:fourier]. -/
private theorem quad_shell_card (R : ℕ) :
    (Finset.univ.filter fun p : Site n => lattice_shell p ≤ R).card ≤ (2 * R + 1) ^ 2 := by
  have h : (Finset.univ.filter fun p : Site n => lattice_shell p ≤ R).card ≤
      (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1.valMinAbs, p.2.valMinAbs)) (fun p hp => ?_)
      fun p _ q _ h => ?_
    · have := (Finset.mem_filter.1 hp).2
      simp only [lattice_shell] at this
      simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
      omega
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  refine h.trans (le_of_eq ?_)
  have h1 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [Finset.card_product, Int.card_Icc, h1, sq]

/-- The band `j` has at most `16 · 4^j` frequencies, proof of Lemma 32 [tube:elim]. -/
private theorem quad_band_card (j : ℕ) :
    ((Finset.univ.filter fun q : Site n => tubeBand q = j).card : ℝ) ≤ 16 * 4 ^ j := by
  have h1 : (Finset.univ.filter fun q : Site n => tubeBand q = j).card ≤
      (Finset.univ.filter fun q : Site n => lattice_shell q ≤ 2 ^ (j + 1) - 1).card := by
    refine Finset.card_le_card fun q hq => ?_
    have h := quad_band_lt (Finset.mem_filter.1 hq).2.le
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have h2 : 2 * (2 ^ (j + 1) - 1) + 1 ≤ 4 * 2 ^ j := by
    have h3 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have h4 : (4 * 2 ^ j) ^ 2 = 16 * 4 ^ j := by
    rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]; norm_num
  have h5 := h1.trans ((quad_shell_card _).trans ((Nat.pow_le_pow_left h2 2).trans h4.le))
  exact_mod_cast h5

/-- On the band `j` the number `1 + a(q)` is not zero and its inverse is between `0` and `4^{-j}`,
proof of Lemma 32 [tube:elim]. -/
private theorem quad_weight {q : Site n} {j : ℕ} (h : tubeBand q = j) :
    1 + gridSymbol q ≠ 0 ∧ 0 ≤ (1 + gridSymbol q)⁻¹ ∧
      (1 + gridSymbol q)⁻¹ ≤ ((4 : ℝ) ^ j)⁻¹ := by
  have hsq : ∀ a : ℤ, ((a.natAbs : ℕ) : ℝ) ^ 2 = (a : ℝ) ^ 2 := fun a => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hsh : (lattice_shell q : ℝ) ^ 2 ≤ freqSq q := by
    unfold lattice_shell freqSq
    rcases le_total q.1.valMinAbs.natAbs q.2.valMinAbs.natAbs with hle | hle
    · rw [max_eq_right hle, hsq]; nlinarith [sq_nonneg (q.1.valMinAbs : ℝ)]
    · rw [max_eq_left hle, hsq]; nlinarith [sq_nonneg (q.2.valMinAbs : ℝ)]
  have hf : 0 ≤ freqSq q := by unfold freqSq; positivity
  have h1 := (gridSymbol_bounds q).1
  refine ⟨(by linarith : (0 : ℝ) < 1 + gridSymbol q).ne', inv_nonneg.2 (by linarith),
    inv_anti₀ (by positivity) ?_⟩
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; simp; linarith
  · have h3 : 2 ^ j ≤ lattice_shell q := by
      rw [← h]; unfold tubeBand
      refine Nat.pow_log_le_self 2 fun h4 => ?_
      rw [tubeBand, h4] at h; simp at h; omega
    have h4 : ((2 : ℝ) ^ j) ^ 2 ≤ (lattice_shell q : ℝ) ^ 2 := by
      gcongr; exact_mod_cast h3
    have h5 : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h5]; linarith

/-! ### The coefficients of the multiplier -/

/-- `ξ̂(a)` as a linear form of the array, §73.1 [tube:fourier]. -/
private theorem quad_xi_eq (V : Site n → ℝ) (a : Site n) :
    tubeXi V a = ∑ x, (-(n : ℂ)⁻¹ * star (Anderson2D.Fourier.phase n a x)) * (V x : ℂ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [tubeXi, gridHat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  field_simp

/-- The multiplier is additive in the array, §73.1 [tube:fourier]. -/
private theorem quad_xi_add (V δ : Site n → ℝ) (p : Site n) :
    tubeXi (fun x => V x + δ x) p = tubeXi V p + tubeXi δ p := by
  rw [quad_xi_eq, quad_xi_eq, quad_xi_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

/-- The linear forms of `ξ̂` are orthonormal, §73.1 [tube:fourier]. -/
private theorem quad_xi_orth (a b : Site n) :
    ∑ x, star (-(n : ℂ)⁻¹ * star (Anderson2D.Fourier.phase n a x)) *
        (-(n : ℂ)⁻¹ * star (Anderson2D.Fourier.phase n b x)) = if a = b then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 : ∀ x : Site n, star (-(n : ℂ)⁻¹ * star (Anderson2D.Fourier.phase n a x)) *
      (-(n : ℂ)⁻¹ * star (Anderson2D.Fourier.phase n b x)) =
        ((n : ℂ) ^ 2)⁻¹ * Anderson2D.Fourier.phase n (a - b) x := by
    intro x
    have h2 : Anderson2D.Fourier.phase n a x * star (Anderson2D.Fourier.phase n b x) =
        Anderson2D.Fourier.phase n (a - b) x := by
      have h3 : ∀ c d y : ZMod n, (ZMod.stdAddChar (c * y) : ℂ) *
          star (ZMod.stdAddChar (d * y) : ℂ) = ZMod.stdAddChar ((c - d) * y) := by
        intro c d y
        rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_mul,
          sub_eq_add_neg]
      simp only [Anderson2D.Fourier.phase, star_mul', Prod.fst_sub, Prod.snd_sub, ← h3]
      ring
    rw [← h2, star_mul', star_star, star_neg, star_inv₀, star_natCast, sq, mul_inv]
    ring
  rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, Anderson2D.Fourier.phase_sum]
  simp only [sub_eq_zero]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero 2 hn)
  · exact mul_zero _

end

/-! ### A centred quadratic form with a complex matrix -/

section

variable {κ ι : Type*} [Fintype ι]

/-- A sum over two sites and two indices with the sites summed last, §3.2 [ext:2.2]. -/
private theorem quad_swap (J : Finset κ) (F : ι → ι → κ → κ → ℂ) :
    ∑ x, ∑ y, ∑ q ∈ J, ∑ q' ∈ J, F x y q q' = ∑ q ∈ J, ∑ q' ∈ J, ∑ x, ∑ y, F x y q q' := by
  calc _ = ∑ x, ∑ q ∈ J, ∑ q' ∈ J, ∑ y, F x y q q' := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm

/-- The squared Hilbert–Schmidt norm of a sum of rank-one matrices over two orthonormal families,
proof of Lemma 32 [tube:elim]. -/
private theorem quad_hs [DecidableEq κ] (J : Finset κ) (w : κ → ℝ) (u v : κ → ι → ℂ)
    (hu : ∀ q q', ∑ x, star (u q x) * u q' x = if q = q' then 1 else 0)
    (hv : ∀ q q', ∑ y, star (v q y) * v q' y = if q = q' then 1 else 0) :
    ∑ x, ∑ y, ‖∑ q ∈ J, (w q : ℂ) * star (u q x) * v q y‖ ^ 2 = ∑ q ∈ J, w q ^ 2 := by
  have key : ∀ x y, ((‖∑ q ∈ J, (w q : ℂ) * star (u q x) * v q y‖ ^ 2 : ℝ) : ℂ) =
      ∑ q ∈ J, ∑ q' ∈ J, ((w q : ℂ) * (w q' : ℂ)) * (star (u q x) * u q' x) *
        (star (v q' y) * v q y) := by
    intro x y
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    simp only [← starRingEnd_apply, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have hfac : ∀ q q', ∑ x, ∑ y, ((w q : ℂ) * (w q' : ℂ)) * (star (u q x) * u q' x) *
      (star (v q' y) * v q y) = ((w q : ℂ) * (w q' : ℂ)) * (∑ x, star (u q x) * u q' x) *
        (∑ y, star (v q' y) * v q y) := by
    intro q q'
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  have h : ((∑ x, ∑ y, ‖∑ q ∈ J, (w q : ℂ) * star (u q x) * v q y‖ ^ 2 : ℝ) : ℂ) =
      ((∑ q ∈ J, w q ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, key]
    rw [quad_swap]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [hfac, hu, hv]
    rw [Finset.sum_eq_single q]
    · simp [sq]
    · intro q' _ hq'
      simp [Ne.symm hq']
    · exact fun h => absurd hq h
  exact_mod_cast h

/-- The centred quadratic form of a sum of rank-one matrices is the sum of the products of the two
linear forms minus the trace, proof of Lemma 32 [tube:elim]. -/
private theorem quad_centred_form [DecidableEq ι] (J : Finset κ) (w : κ → ℝ) (u v : κ → ι → ℂ)
    (V : ι → ℝ) :
    ∑ x, ∑ y, (∑ q ∈ J, (w q : ℂ) * star (u q x) * v q y) *
        ((V x * V y - if x = y then 1 else 0 : ℝ) : ℂ) =
      (∑ q ∈ J, (w q : ℂ) * star (∑ x, u q x * (V x : ℂ)) * (∑ y, v q y * (V y : ℂ))) -
        ∑ q ∈ J, (w q : ℂ) * ∑ x, star (u q x) * v q x := by
  have h1 : ∑ x, ∑ y, (∑ q ∈ J, (w q : ℂ) * star (u q x) * v q y) * ((V x : ℂ) * (V y : ℂ)) =
      ∑ q ∈ J, (w q : ℂ) * star (∑ x, u q x * (V x : ℂ)) * (∑ y, v q y * (V y : ℂ)) := by
    have h2 : ∀ q, (w q : ℂ) * star (∑ x, u q x * (V x : ℂ)) * (∑ y, v q y * (V y : ℂ)) =
        ∑ x, ∑ y, (w q : ℂ) * star (u q x) * v q y * ((V x : ℂ) * (V y : ℂ)) := by
      intro q
      rw [star_sum, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [← starRingEnd_apply, map_mul, Complex.conj_ofReal]
      ring
    rw [Finset.sum_congr rfl fun q _ => h2 q]
    simp only [Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have h3 : ∑ x, ∑ y, (∑ q ∈ J, (w q : ℂ) * star (u q x) * v q y) *
      (if x = y then (1 : ℂ) else 0) = ∑ q ∈ J, (w q : ℂ) * ∑ x, star (u q x) * v q x := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
  have h4 : ∀ x y : ι, ((V x * V y - if x = y then 1 else 0 : ℝ) : ℂ) =
      (V x : ℂ) * (V y : ℂ) - if x = y then 1 else 0 := by
    intro x y
    split_ifs <;> simp
  simp only [h4, mul_sub, Finset.sum_sub_distrib, h1, h3]

/-- The Gaussian quadratic form of the symmetric part of a real matrix, §3.2 [ext:2.2]. -/
private theorem quad_sym [DecidableEq ι] (R : ι → ι → ℝ) (g : ι → ℝ) :
    gaussChaos (Matrix.of fun x y => (R x y + R y x) / 2) g =
      ∑ x, ∑ y, R x y * (g x * g y - if x = y then 1 else 0) := by
  have h1 : ∑ x, ∑ y, R y x * (g x * g y - if x = y then 1 else 0) =
      ∑ x, ∑ y, R x y * (g x * g y - if x = y then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [eq_comm (a := y), mul_comm (g y)]
  have h2 : ∀ x y, (R x y + R y x) / 2 * (g x * g y - if x = y then 1 else 0) =
      R x y * (g x * g y - if x = y then 1 else 0) / 2 +
        R y x * (g x * g y - if x = y then 1 else 0) / 2 := fun _ _ => by ring
  simp only [gaussChaos, Matrix.of_apply, h2, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [h1, add_halves]

/-- The Hilbert–Schmidt norm of the symmetric part of a real matrix is at most that of the matrix,
§3.2 [ext:2.2]. -/
private theorem quad_sym_hs (R : ι → ι → ℝ) {h : ℝ} (h0 : 0 ≤ h)
    (hR : ∑ x, ∑ y, R x y ^ 2 ≤ h ^ 2) :
    matrixHS (Matrix.of fun x y => (R x y + R y x) / 2) ≤ h := by
  refine Real.sqrt_le_iff.2 ⟨h0, ?_⟩
  have h1 : ∑ x, ∑ y, R y x ^ 2 = ∑ x, ∑ y, R x y ^ 2 := Finset.sum_comm
  have h2 : ∀ x y, ((R x y + R y x) / 2) ^ 2 ≤ R x y ^ 2 / 2 + R y x ^ 2 / 2 := fun x y => by
    nlinarith [sq_nonneg (R x y - R y x)]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h2 x y).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [h1, add_halves]
  exact hR

/-- The tail of a centred quadratic form with a complex matrix of Hilbert–Schmidt norm at most
`h`, from its real and imaginary parts, proof of Lemma 32 [tube:elim]. -/
private theorem quad_chaos_tail [DecidableEq ι] (M : ι → ι → ℂ) {h t : ℝ} (h0 : 0 ≤ h) (ht : 0 ≤ t)
    (hM : ∑ x, ∑ y, ‖M x y‖ ^ 2 ≤ h ^ 2) :
    Anderson2D.Grid.stdGauss ι
        {g | t * h < ‖∑ x, ∑ y, M x y * ((g x * g y - if x = y then 1 else 0 : ℝ) : ℂ)‖} ≤
      ENNReal.ofReal (4 * Real.exp (1 / 8) * Real.exp (-(t / 8))) := by
  have hpart : ∀ R : ι → ι → ℝ, (∀ x y, |R x y| ≤ ‖M x y‖) →
      Anderson2D.Grid.stdGauss ι
          {g | t * h / 2 < |∑ x, ∑ y, R x y * (g x * g y - if x = y then 1 else 0)|} ≤
        ENNReal.ofReal (2 * Real.exp (1 / 8) * Real.exp (-(t / 8))) := by
    intro R hR
    have hA : (Matrix.of fun x y => (R x y + R y x) / 2).IsSymm :=
      Matrix.IsSymm.ext fun x y => by simp only [Matrix.of_apply, add_comm]
    have hHS : matrixHS (Matrix.of fun x y => (R x y + R y x) / 2) ≤ h := by
      refine quad_sym_hs R h0 ((Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_).trans
        hM)
      rw [← sq_abs (R x y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hR x y) 2
    have e : t / 2 / 4 = t / 8 := by ring
    refine (measure_mono fun g hg => ?_).trans ((gaussChaos_tail_le hA (t / 2)).trans_eq
      (by rw [e]))
    have h1 : t * h / 2 < |∑ x, ∑ y, R x y * (g x * g y - if x = y then 1 else 0)| := hg
    rw [← quad_sym R g] at h1
    have h2 := mul_le_mul_of_nonneg_left hHS (show 0 ≤ t / 2 by linarith)
    have h3 : t / 2 * h = t * h / 2 := by ring
    exact (h2.trans_eq h3).trans_lt h1
  have hre := hpart (fun x y => (M x y).re) fun x y => Complex.abs_re_le_norm _
  have him := hpart (fun x y => (M x y).im) fun x y => Complex.abs_im_le_norm _
  have hsum : 4 * Real.exp (1 / 8) * Real.exp (-(t / 8)) =
      2 * Real.exp (1 / 8) * Real.exp (-(t / 8)) +
        2 * Real.exp (1 / 8) * Real.exp (-(t / 8)) := by ring
  rw [hsum, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono fun g hg => ?_)
    ((measure_union_le _ _).trans (add_le_add hre him))
  have h1 : t * h < ‖∑ x, ∑ y, M x y * ((g x * g y - if x = y then 1 else 0 : ℝ) : ℂ)‖ := hg
  have hr : (∑ x, ∑ y, M x y * ((g x * g y - if x = y then 1 else 0 : ℝ) : ℂ)).re =
      ∑ x, ∑ y, (M x y).re * (g x * g y - if x = y then 1 else 0) := by
    simp only [Complex.re_sum, Complex.re_mul_ofReal]
  have hi : (∑ x, ∑ y, M x y * ((g x * g y - if x = y then 1 else 0 : ℝ) : ℂ)).im =
      ∑ x, ∑ y, (M x y).im * (g x * g y - if x = y then 1 else 0) := by
    simp only [Complex.im_sum, Complex.im_mul_ofReal]
  have h2 := h1.trans_le (Complex.norm_le_abs_re_add_abs_im _)
  rw [hr, hi] at h2
  rcases le_or_gt
    |∑ x, ∑ y, (M x y).re * (g x * g y - if x = y then 1 else 0)| (t * h / 2) with h3 | h3
  · refine Or.inr (show t * h / 2 < _ from ?_)
    linarith
  · exact Or.inl h3

end

/-! ### One entry of `Z` -/

section

variable {n : ℕ} [NeZero n]

/-- The entry vanishes unless both frequencies are at least three bands below `j`, proof of
Lemma 32 [tube:elim]. -/
private theorem quad_entry_zero (V : Site n → ℝ) {j : ℕ} {p p' : Site n}
    (h : ¬(tubeBand p + 3 ≤ j ∧ tubeBand p' + 3 ≤ j)) : tubeEntry j V p p' = 0 := by
  have h1 : ¬tubeBand p + 3 ≤ j ∨ ¬tubeBand p' + 3 ≤ j := not_and_or.1 h
  unfold tubeEntry
  have h2 : ∀ q : Site n, (if tubeBand q = j then star (tubeRaise V q p) *
      (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * tubeRaise V q p' else 0) = 0 := by
    intro q
    split_ifs with hq
    · rcases h1 with h1 | h1
      · simp [tubeRaise, hq, h1]
      · simp [tubeRaise, hq, h1]
    · rfl
  simp only [h2, Finset.sum_const_zero, zero_sub, neg_eq_zero]
  split_ifs with h3
  · have : ¬tubeBand p + 3 ≤ j := by rcases h1 with h | h; exacts [h, h3 ▸ h]
    simp [this]
  · rfl

/-- A permitted entry is a centred quadratic form of the array with Hilbert–Schmidt norm at most
`4 · 2^{-j}`, proof of Lemma 32 [tube:elim]. -/
private theorem quad_entry_form {j : ℕ} {p p' : Site n} (hp : tubeBand p + 3 ≤ j)
    (hp' : tubeBand p' + 3 ≤ j) : ∃ M : Site n → Site n → ℂ,
      (∀ V : Site n → ℝ, tubeEntry j V p p' =
        ∑ x, ∑ y, M x y * ((V x * V y - if x = y then 1 else 0 : ℝ) : ℂ)) ∧
      ∑ x, ∑ y, ‖M x y‖ ^ 2 ≤ (4 * (2 ^ j)⁻¹) ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e : Site n → Site n → ℂ, ∀ a x, e a x =
      -(n : ℂ)⁻¹ * star (Anderson2D.Fourier.phase n a x) := ⟨_, fun _ _ => rfl⟩
  have horth : ∀ a b : Site n, ∑ x, star (e a x) * e b x = if a = b then 1 else 0 := by
    intro a b
    simp only [he]
    exact quad_xi_orth a b
  have hxi : ∀ (V : Site n → ℝ) (a : Site n), tubeXi V a = ∑ x, e a x * (V x : ℂ) := by
    intro V a
    simp only [he]
    exact quad_xi_eq V a
  have hu : ∀ s q q' : Site n, ∑ x, star (e (q - s) x) * e (q' - s) x =
      if q = q' then 1 else 0 := by
    intro s q q'
    simp only [horth, sub_left_inj]
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Site n), J = Finset.univ.filter fun q => tubeBand q = j :=
    ⟨_, rfl⟩
  have hJq : ∀ q ∈ J, tubeBand q = j := fun q hq => by
    rw [hJ] at hq
    exact (Finset.mem_filter.1 hq).2
  refine ⟨fun x y => ∑ q ∈ J, (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * star (e (q - p) x) *
    e (q - p') y, fun V => ?_, ?_⟩
  · rw [quad_centred_form J (fun q => (1 + gridSymbol q)⁻¹) (fun q => e (q - p))
      (fun q => e (q - p')) V]
    unfold tubeEntry
    have h1 : (∑ q, if tubeBand q = j then star (tubeRaise V q p) *
          (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * tubeRaise V q p' else 0) =
        ∑ q ∈ J, (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * star (∑ x, e (q - p) x * (V x : ℂ)) *
          (∑ y, e (q - p') y * (V y : ℂ)) := by
      rw [← Finset.sum_filter, ← hJ]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' := hJq q hq
      have r1 : tubeRaise V q p = ∑ x, e (q - p) x * (V x : ℂ) := by
        rw [← hxi]
        simp only [tubeRaise, Matrix.of_apply, hq', ite_eq_left hp]
      have r2 : tubeRaise V q p' = ∑ y, e (q - p') y * (V y : ℂ) := by
        rw [← hxi]
        simp only [tubeRaise, Matrix.of_apply, hq', ite_eq_left hp']
      rw [r1, r2]
      ring
    have h2 : (if p = p' then ((∑ q : Site n, if tubeBand q = j ∧ tubeBand p + 3 ≤ j then
          (1 + gridSymbol q)⁻¹ else 0 : ℝ) : ℂ) else 0) =
        ∑ q ∈ J, (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) *
          ∑ x, star (e (q - p) x) * e (q - p') x := by
      simp only [hp, and_true, horth, sub_right_inj, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, ← hJ, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Complex.ofReal_sum]
    rw [h1, h2]
  · rw [quad_hs J (fun q => (1 + gridSymbol q)⁻¹) (fun q => e (q - p)) (fun q => e (q - p'))
      (hu p) (hu p')]
    have h1 : ∀ q ∈ J, ((1 + gridSymbol q)⁻¹) ^ 2 ≤ (((4 : ℝ) ^ j)⁻¹) ^ 2 := fun q hq =>
      pow_le_pow_left₀ (quad_weight (hJq q hq)).2.1 (quad_weight (hJq q hq)).2.2 2
    have h2 : (J.card : ℝ) ≤ 16 * 4 ^ j := by
      rw [hJ]
      exact quad_band_card j
    have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq ?_
    rw [h4]
    field_simp
    ring

end

/-- One entry of `Z` with the intermediate index in the band `j` has an exponential tail at the
scale `2^{-j}`, proof of Lemma 32 [tube:elim]. -/
theorem tubeEntry_tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n] (j : ℕ) (p p' : Site n)
    (t : ℝ), 0 ≤ t → noiseLaw n {V | t < 2 ^ j * ‖tubeEntry j V p p'‖} ≤
      ENNReal.ofReal (C * Real.exp (-c * t)) := by
  refine ⟨1 / 32, 4 * Real.exp (1 / 8), by norm_num, by positivity, fun n _ j p p' t ht => ?_⟩
  by_cases hp : tubeBand p + 3 ≤ j ∧ tubeBand p' + 3 ≤ j
  swap
  · have h0 : {V : Site n → ℝ | t < 2 ^ j * ‖tubeEntry j V p p'‖} = ∅ := by
      ext V
      simp [quad_entry_zero V hp, not_lt.2 ht]
    rw [h0, measure_empty]
    exact zero_le
  obtain ⟨M, hM, hHS⟩ := quad_entry_form hp.1 hp.2
  have hlaw : noiseLaw n = Anderson2D.Grid.stdGauss (Site n) := by
    simp only [noiseLaw, Anderson2D.Grid.stdGauss]
  have he : -(t / 4 / 8) = -(1 / 32) * t := by ring
  rw [hlaw, ← he]
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  refine (measure_mono fun V hV => ?_).trans
    (quad_chaos_tail M (h := 4 * (2 ^ j)⁻¹) (t := t / 4) (by positivity) (by positivity) hHS)
  have h1 : t < 2 ^ j * ‖tubeEntry j V p p'‖ := hV
  have h2 : t / 4 * (4 * (2 ^ j)⁻¹) = t / 2 ^ j := by field_simp
  rw [Set.mem_ofPred_eq, ← hM V, h2, div_lt_iff₀' h2j]
  exact h1

/-! ### The supremum of the entries -/

section

variable {n : ℕ} [NeZero n]

/-- Each normalized entry is at most `B₂`, proof of Lemma 32 [tube:elim]. -/
private theorem quad_le_sup (V : Site n → ℝ) (j : Fin (Nat.log 2 n + 1)) (p p' : Site n) :
    2 ^ (j : ℕ) * ‖tubeEntry j V p p'‖ / (1 + (j : ℝ)) ≤ tubeSupTwo V :=
  le_ciSup (f := fun i : Fin (Nat.log 2 n + 1) × Site n × Site n =>
    2 ^ (i.1 : ℕ) * ‖tubeEntry i.1 V i.2.1 i.2.2‖ / (1 + (i.1 : ℝ)))
    (Set.finite_range _).bddAbove (j, p, p')

omit [NeZero n] in
/-- `|p - q|_∞ ≤ |p|_∞ + |q|_∞` on the cyclic frequencies, §73.1 [tube:fourier]. -/
private theorem quad_shell_sub (p q : Site n) :
    lattice_shell (p - q) ≤ lattice_shell p + lattice_shell q := by
  have h : ∀ a b : ZMod n, (a - b).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + b.valMinAbs.natAbs := by
    intro a b
    rw [sub_eq_add_neg]
    refine (ZMod.natAbs_valMinAbs_add_le a (-b)).trans ((Int.natAbs_add_le _ _).trans ?_)
    rw [ZMod.natAbs_valMinAbs_neg]
  have h1 := h p.1 q.1
  have h2 := h p.2 q.2
  simp only [lattice_shell, Prod.fst_sub, Prod.snd_sub]
  omega

/-- The column of `C₁` in one band against the truncated coefficients, proof of Lemma 32
[tube:elim]. -/
private theorem quad_raise_col (V : Site n → ℝ) (j : ℕ) (p : Site n) :
    ∑ q, (if tubeBand q = j then ‖tubeRaise V q p‖ else 0) ^ 2 ≤
      ∑ s : Site n, if lattice_shell s ≤ 8 * 2 ^ j then ‖tubeXi V s‖ ^ 2 else 0 := by
  rw [← Equiv.sum_comp (Equiv.subRight p) fun s : Site n =>
    if lattice_shell s ≤ 8 * 2 ^ j then ‖tubeXi V s‖ ^ 2 else 0]
  refine Finset.sum_le_sum fun q _ => ?_
  simp only [Equiv.subRight_apply, tubeRaise, Matrix.of_apply]
  by_cases h1 : tubeBand q = j
  · by_cases h2 : tubeBand p + 3 ≤ tubeBand q
    · have h3 : lattice_shell (q - p) ≤ 8 * 2 ^ j := by
        have g1 := quad_band_lt h1.le
        have g2 := quad_band_lt (show tubeBand p ≤ j by omega)
        have g3 := quad_shell_sub q p
        rw [pow_succ] at g1 g2; omega
      simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, le_refl]
    · rw [ite_eq_left h1, ite_eq_right h2, norm_zero, zero_pow two_ne_zero]
      split_ifs <;> positivity
  · rw [ite_eq_right h1, zero_pow two_ne_zero]
    split_ifs <;> positivity

end

/-- `P(B₂ > t) ≤ C e^{-c t}`, proof of Lemma 32 [tube:elim]. -/
theorem tubeSupTwo_tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℝ), 0 ≤ t →
    noiseLaw n {V | t < tubeSupTwo V} ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := by
  obtain ⟨c, C, hc, hC, he⟩ := tubeEntry_tail
  refine ⟨c / 2, max (Real.exp 4) (1250 * C), by positivity, by positivity, fun n _ t ht => ?_⟩
  by_cases ht8 : c * t < 8
  · have : IsProbabilityMeasure (noiseLaw n) := by
      unfold noiseLaw
      infer_instance
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 : ℝ) ≤ Real.exp 4 * Real.exp (-(c / 2) * t) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      _ ≤ _ := by gcongr; exact le_max_left _ _
  push Not at ht8
  let P : ℕ → Finset (Site n × Site n) := fun j =>
    (Finset.univ.filter fun p : Site n => lattice_shell p ≤ 2 ^ (j + 1)) ×ˢ
      Finset.univ.filter fun p : Site n => lattice_shell p ≤ 2 ^ (j + 1)
  have hP : ∀ j, ((P j).card : ℝ) ≤ 625 * 16 ^ j := by
    intro j
    have h1 := quad_shell_card (n := n) (2 ^ (j + 1))
    have h2 : (2 * 2 ^ (j + 1) + 1) ^ 2 ≤ 25 * 4 ^ j := by
      have h3 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      calc (2 * 2 ^ (j + 1) + 1) ^ 2 ≤ (5 * 2 ^ j) ^ 2 :=
            Nat.pow_le_pow_left (by rw [pow_succ]; omega) 2
        _ = 25 * 4 ^ j := by rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]; norm_num
    have h4 := Nat.mul_le_mul (h1.trans h2) (h1.trans h2)
    have h5 : 25 * 4 ^ j * (25 * 4 ^ j) = 625 * 16 ^ j := by
      rw [show (16 : ℕ) = 4 * 4 from rfl, mul_pow]; ring
    simp only [P, Finset.card_product]
    exact_mod_cast h4.trans h5.le
  have hzero : ∀ (j : ℕ) (V : Site n → ℝ) (x : Site n × Site n), x ∉ P j →
      tubeEntry j V x.1 x.2 = 0 := by
    intro j V x hx
    refine quad_entry_zero V fun hcon => hx (Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩)
    · exact (quad_band_lt (show tubeBand x.1 ≤ j by omega)).le
    · exact (quad_band_lt (show tubeBand x.2 ≤ j by omega)).le
  have hsub : {V : Site n → ℝ | t < tubeSupTwo V} ⊆ ⋃ j ∈ Finset.range (Nat.log 2 n + 1),
      ⋃ x ∈ P j, {V | t * (1 + j) < 2 ^ j * ‖tubeEntry j V x.1 x.2‖} := by
    intro V hV
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show t < ⨆ i : Fin (Nat.log 2 n + 1) × Site n × Site n,
      2 ^ (i.1 : ℕ) * ‖tubeEntry i.1 V i.2.1 i.2.2‖ / (1 + (i.1 : ℝ)) from hV)
    simp only [Set.mem_iUnion]
    rw [lt_div_iff₀ (by positivity)] at hi
    refine ⟨i.1, Finset.mem_range.2 i.1.isLt, i.2, ?_, hi⟩
    by_contra hcon
    rw [hzero _ V _ hcon, norm_zero, mul_zero] at hi
    exact absurd hi (not_lt.2 (by positivity))
  have hj : ∀ j : ℕ, 625 * 16 ^ j * (C * Real.exp (-c * (t * (1 + j)))) ≤
      625 * C * Real.exp (-(c / 2) * t) * (1 / 2) ^ j := by
    intro j
    have h1 : Real.exp (-c * (t * (1 + j))) = Real.exp (-c * t) * Real.exp (-(c * t)) ^ j := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (-c * t) ≤ Real.exp (-(c / 2) * t) := Real.exp_le_exp.2 (by nlinarith)
    have h3 : 16 * Real.exp (-(c * t)) ≤ 1 / 2 := by
      have h4 : Real.exp (-(c * t)) ≤ Real.exp (-8) := Real.exp_le_exp.2 (by linarith)
      have h5 : (32 : ℝ) ≤ Real.exp 8 := by
        have : (2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := by gcongr; linarith [Real.exp_one_gt_d9]
        rw [← Real.exp_natCast_mul] at this; norm_num at this; linarith
      have h6 : Real.exp (-8) ≤ 32⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h5
      linarith
    calc _ = 625 * C * Real.exp (-c * t) * (16 * Real.exp (-(c * t))) ^ j := by
          rw [h1, mul_pow]; ring
      _ ≤ _ := by gcongr
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc _ ≤ ∑ j ∈ Finset.range (Nat.log 2 n + 1),
        ENNReal.ofReal (625 * C * Real.exp (-(c / 2) * t) * (1 / 2) ^ j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
          fun x _ => he n j x.1 x.2 (t * (1 + j)) (by positivity)).trans ?_)
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hP j) (by positivity)).trans
          (hj j))
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (Nat.log 2 n + 1),
        625 * C * Real.exp (-(c / 2) * t) * (1 / 2) ^ j) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        have h1 : ∑ j ∈ Finset.range (Nat.log 2 n + 1), ((1 : ℝ) / 2) ^ j ≤ 2 := by
          have := (summable_geometric_two).sum_le_tsum (Finset.range (Nat.log 2 n + 1))
            fun _ _ => by positivity
          rwa [tsum_geometric_two] at this
        calc _ ≤ 625 * C * Real.exp (-(c / 2) * t) * 2 := by gcongr
          _ = 1250 * C * Real.exp (-(c / 2) * t) := by ring
          _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The change of `B₂` under an increment of norm at most one: the cross terms are bounded by `B₁`,
proof of Lemma 32 [tube:elim]. -/
theorem tubeSupTwo_shift : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (V δ : Site n → ℝ),
    ∑ x, δ x ^ 2 ≤ 1 →
      tubeSupTwo (fun x => V x + δ x) ≤ tubeSupTwo V + C * (1 + tubeSupOne V) := by
  refine ⟨2, by norm_num, fun n _ V δ hδ => ?_⟩
  have hB0 : 0 ≤ tubeSupOne V :=
    Real.iSup_nonneg fun i => div_nonneg (norm_nonneg _) (by positivity)
  refine ciSup_le fun i => ?_
  obtain ⟨i, p, p'⟩ := i
  have hjn : (i : ℕ) ≤ Nat.log 2 n := by omega
  have h1 := quad_le_sup V i p p'
  refine le_trans ?_ (add_le_add_left h1 _)
  dsimp only
  set j : ℕ := (i : ℕ)
  have hj : 0 < 1 + (j : ℝ) := by positivity
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨r, hr⟩ : ∃ r : (Site n → ℝ) → Site n → Site n → ℝ, ∀ U s q,
      r U s q = if tubeBand q = j then ‖tubeRaise U q s‖ else 0 := ⟨_, fun _ _ _ => rfl⟩
  have hr0 : ∀ U s q, 0 ≤ r U s q := fun U s q => by rw [hr]; split_ifs <;> positivity
  have hrV : ∀ s, Real.sqrt (∑ q, r V s q ^ 2) ≤ tubeSupOne V * ((1 + j) * 2 ^ j) := fun s => by
    simp only [hr]
    exact Real.sqrt_le_iff.2
      ⟨by positivity, (quad_raise_col V j s).trans (tubeSupOne_sq n V hjn)⟩
  have hrδ : ∀ s, Real.sqrt (∑ q, r δ s q ^ 2) ≤ 1 := fun s => by
    simp only [hr]
    rw [Real.sqrt_le_one]
    refine (quad_raise_col δ j s).trans (le_trans (Finset.sum_le_sum fun a _ => ?_)
      ((tubeXi_parseval δ).trans_le hδ))
    split_ifs
    · exact le_rfl
    · positivity
  have hcs : ∀ U U' s s' a b, 0 ≤ a → Real.sqrt (∑ q, r U s q ^ 2) ≤ a →
      Real.sqrt (∑ q, r U' s' q ^ 2) ≤ b → ∑ q, r U s q * r U' s' q ≤ a * b :=
    fun U U' s s' a b ha h1 h2 => (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      (mul_le_mul h1 h2 (Real.sqrt_nonneg _) ha)
  have hd : ‖tubeEntry j (fun x => V x + δ x) p p' - tubeEntry j V p p'‖ ≤
      ((4 : ℝ) ^ j)⁻¹ * (2 * (tubeSupOne V * ((1 + j) * 2 ^ j)) + 1) := by
    unfold tubeEntry
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have g1 : ∀ q, ‖(if tubeBand q = j then star (tubeRaise (fun x => V x + δ x) q p) *
        (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * tubeRaise (fun x => V x + δ x) q p' else 0) -
        (if tubeBand q = j then star (tubeRaise V q p) * (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) *
          tubeRaise V q p' else 0)‖ ≤ ((4 : ℝ) ^ j)⁻¹ *
        (r V p q * r δ p' q + r δ p q * r V p' q + r δ p q * r δ p' q) := by
      intro q
      by_cases hq : tubeBand q = j
      · have e : ∀ s, tubeRaise (fun x => V x + δ x) q s = tubeRaise V q s + tubeRaise δ q s := by
          intro s; simp only [tubeRaise, Matrix.of_apply]; split_ifs
          · exact quad_xi_add _ _ _
          · exact (add_zero _).symm
        have e0 := (quad_weight hq).2.1
        simp only [hr, ite_eq_left hq, e, star_add]
        have e2 : (star (tubeRaise V q p) + star (tubeRaise δ q p)) *
            (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * (tubeRaise V q p' + tubeRaise δ q p') -
            star (tubeRaise V q p) * (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * tubeRaise V q p' =
            (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * (star (tubeRaise V q p) * tubeRaise δ q p' +
              star (tubeRaise δ q p) * tubeRaise V q p' +
              star (tubeRaise δ q p) * tubeRaise δ q p') := by ring
        rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg e0]
        refine mul_le_mul (quad_weight hq).2.2 ?_ (norm_nonneg _) (by positivity)
        refine (norm_add₃_le).trans (le_of_eq ?_)
        simp only [norm_mul, norm_star]
      · simp [hq, hr]
    refine (Finset.sum_le_sum fun q _ => g1 q).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a0 : 0 ≤ tubeSupOne V * ((1 + j) * 2 ^ j) := by positivity
    have a1 := hcs V δ p p' _ _ a0 (hrV p) (hrδ p')
    have a2 := hcs δ V p p' _ _ zero_le_one (hrδ p) (hrV p')
    have a3 := hcs δ δ p p' _ _ zero_le_one (hrδ p) (hrδ p')
    linarith
  rw [div_add' _ _ _ hj.ne', div_le_div_iff_of_pos_right hj]
  have h3 : ‖tubeEntry j (fun x => V x + δ x) p p'‖ ≤ ‖tubeEntry j V p p'‖ +
      ((4 : ℝ) ^ j)⁻¹ * (2 * (tubeSupOne V * ((1 + j) * 2 ^ j)) + 1) := by
    have := norm_sub_norm_le (tubeEntry j (fun x => V x + δ x) p p') (tubeEntry j V p p')
    linarith
  have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  calc _ ≤ 2 ^ j * (‖tubeEntry j V p p'‖ +
        ((4 : ℝ) ^ j)⁻¹ * (2 * (tubeSupOne V * ((1 + j) * 2 ^ j)) + 1)) := by gcongr
    _ = 2 ^ j * ‖tubeEntry j V p p'‖ + (2 * tubeSupOne V * (1 + j) + (2 ^ j)⁻¹) := by
        rw [h4]; field_simp
    _ ≤ _ := by
        have : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        have : (0 : ℝ) ≤ j := by positivity
        nlinarith

end AndersonEdge
