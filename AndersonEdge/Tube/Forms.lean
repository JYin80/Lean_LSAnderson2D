module

public import AndersonEdge.Tube.Quad

/-!
# The variable `B` and the three form bounds

The first assertion of Lemma 32 [tube:elim] and the bounds of `D⁻¹C₁`, `J` and `Z` by `B`, with the
gain `N^{-1/8}` when the intermediate index is restricted to the high modes.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace AndersonEdge

section

variable {n : ℕ} [NeZero n]

/-! ### The bands -/

/-- The two suprema are not negative, proof of Lemma 32 [tube:elim]. -/
private theorem form_sup_nonneg (V : Site n → ℝ) : 0 ≤ tubeSupOne V ∧ 0 ≤ tubeSupTwo V :=
  ⟨Real.iSup_nonneg fun _ => div_nonneg (norm_nonneg _) (by positivity),
    Real.iSup_nonneg fun _ => by positivity⟩

/-- The band of a frequency is at most `log₂ n`, §73.1 [tube:fourier]. -/
private theorem form_band_le (p : Site n) : tubeBand p ≤ Nat.log 2 n := by
  refine Nat.log_mono_right ?_
  have h1 := ZMod.natAbs_valMinAbs_le p.1
  have h2 := ZMod.natAbs_valMinAbs_le p.2
  unfold lattice_shell
  omega

omit [NeZero n] in
/-- A frequency whose band is at most `j` has `|q|_∞ < 2^{j+1}`, §73.1 [tube:fourier]. -/
private theorem form_band_lt {q : Site n} {j : ℕ} (h : tubeBand q ≤ j) :
    lattice_shell q < 2 ^ (j + 1) :=
  (Nat.lt_pow_succ_log_self (by norm_num) _).trans_le (Nat.pow_le_pow_right (by norm_num) (by
    unfold tubeBand at h; omega))

omit [NeZero n] in
/-- `|p - q|_∞ ≤ |p|_∞ + |q|_∞` on the cyclic frequencies, §73.1 [tube:fourier]. -/
private theorem form_shell_sub (p q : Site n) :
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

/-- The band `j` has at most `16 · 4^j` frequencies, proof of Lemma 32 [tube:elim]. -/
private theorem form_band_card (j : ℕ) :
    ((Finset.univ.filter fun q : Site n => tubeBand q = j).card : ℝ) ≤ 16 * 4 ^ j := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R + 1 = 2 ^ (j + 1) :=
    ⟨2 ^ (j + 1) - 1, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have h : (Finset.univ.filter fun q : Site n => tubeBand q = j).card ≤
      (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1.valMinAbs, p.2.valMinAbs)) (fun p hp => ?_)
      fun p _ q _ h => ?_
    · have := form_band_lt (Finset.mem_filter.1 hp).2.le
      rw [← hR] at this
      simp only [lattice_shell] at this
      simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
      omega
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  have h1 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [Finset.card_product, Int.card_Icc, h1] at h
  have h2 : 2 * R + 1 ≤ 4 * 2 ^ j := by rw [pow_succ] at hR; omega
  have h3 : (4 : ℕ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have h4 : (Finset.univ.filter fun q : Site n => tubeBand q = j).card ≤ 16 * 4 ^ j := by
    refine h.trans ((Nat.mul_le_mul h2 h2).trans_eq ?_)
    rw [h3]; ring
  exact_mod_cast h4

/-- `1 ≤ ⟨q⟩²`, `4^j ≤ ⟨q⟩²` on the band `j`, and `0 ≤ (1 + a(q))⁻¹ ≤ ⟨q⟩⁻²`
with `1 + a(q) ≠ 0`, §73.1 [tube:fourier]. -/
private theorem form_weight (q : Site n) : 1 ≤ 1 + freqSq q ∧
    (4 : ℝ) ^ tubeBand q ≤ 1 + freqSq q ∧ 0 ≤ (1 + gridSymbol q)⁻¹ ∧
      (1 + gridSymbol q)⁻¹ ≤ (1 + freqSq q)⁻¹ ∧ 1 + gridSymbol q ≠ 0 := by
  have hf : 0 ≤ freqSq q := by unfold freqSq; positivity
  have h1 := (gridSymbol_bounds q).1
  refine ⟨by linarith, ?_, inv_nonneg.2 (by linarith),
    inv_anti₀ (by linarith) (by linarith), (by linarith : (0 : ℝ) < 1 + gridSymbol q).ne'⟩
  rcases Nat.eq_zero_or_pos (lattice_shell q) with h0 | h0
  · rw [tubeBand, h0, Nat.log_zero_right, pow_zero]; linarith
  have hsq : ∀ a : ℤ, ((a.natAbs : ℕ) : ℝ) ^ 2 = (a : ℝ) ^ 2 := fun a => by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hsh : (lattice_shell q : ℝ) ^ 2 ≤ freqSq q := by
    unfold lattice_shell freqSq
    rcases le_total q.1.valMinAbs.natAbs q.2.valMinAbs.natAbs with hle | hle
    · rw [max_eq_right hle, hsq]; nlinarith [sq_nonneg (q.1.valMinAbs : ℝ)]
    · rw [max_eq_left hle, hsq]; nlinarith [sq_nonneg (q.2.valMinAbs : ℝ)]
  have h3 : 2 ^ tubeBand q ≤ lattice_shell q := Nat.pow_log_le_self 2 h0.ne'
  have h4 : ((2 : ℝ) ^ tubeBand q) ^ 2 ≤ (lattice_shell q : ℝ) ^ 2 := by
    gcongr; exact_mod_cast h3
  have h5 : (4 : ℝ) ^ tubeBand q = ((2 : ℝ) ^ tubeBand q) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h5]; linarith

/-- A sum over the frequencies is the sum over the bands, §73.1 [tube:fourier]. -/
private theorem form_split {M : Type*} [AddCommMonoid M] (F : Site n → M) :
    ∑ p, F p = ∑ j ∈ Finset.range (Nat.log 2 n + 1), ∑ p, if tubeBand p = j then F p else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left]
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (form_band_le p))

/-- A power of `4^j` is the `j`-th power of a power of four, §73.1 [tube:fourier]. -/
private theorem form_pow (j : ℕ) (s : ℝ) : ((4 : ℝ) ^ j) ^ s = ((4 : ℝ) ^ s) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

omit [NeZero n] in
/-- The sums of `(1 + j)^k r^j` with `r < 1` are bounded, proof of Lemma 32 [tube:elim]. -/
private theorem form_geom (k : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ S : ℝ, 0 < S ∧ ∀ s : Finset ℕ, ∑ j ∈ s, (1 + (j : ℝ)) ^ k * r ^ j ≤ S := by
  have h : Summable fun j : ℕ => (1 + (j : ℝ)) ^ k * r ^ j := by
    have h3 : Summable fun j : ℕ => (j : ℝ) ^ k * r ^ j :=
      summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg h0.le])
    have h2 : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ k * r ^ (j + 1) :=
      (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ k * r ^ j) 1).2 h3
    refine (h2.mul_right r⁻¹).congr fun j => ?_
    push_cast
    rw [pow_succ, add_comm (j : ℝ)]
    field_simp
  refine ⟨∑' j : ℕ, (1 + (j : ℝ)) ^ k * r ^ j, ?_, fun s => h.sum_le_tsum s fun _ _ => by
    positivity⟩
  exact h.tsum_pos (fun _ => by positivity) 0 (by simp)

/-! ### Products with a truncated multiplier -/

/-- The product with a multiplier bounded by `M` has norm at most `M` in the Fourier basis, proof
of Lemma 32 [tube:elim]. -/
private theorem form_conv (c h : Site n → ℂ) {M : ℝ}
    (hM : ∀ x, ‖∑ p, c p * Anderson2D.Fourier.phase n p x‖ ≤ M) :
    ∑ p, ‖∑ q, c (p - q) * h q‖ ^ 2 ≤ M ^ 2 * ∑ q, ‖h q‖ ^ 2 := by
  have hpar : ∀ g : Site n → ℂ, ∑ p, ‖g p‖ ^ 2 = ∑ x, ‖tubeInv g x‖ ^ 2 := by
    intro g
    have h1 := (tubeHat_inv (tubeInv g)).2.2
    rwa [(tubeHat_inv g).2.1] at h1
  have hph : ∀ p q x : Site n, Anderson2D.Fourier.phase n p x =
      Anderson2D.Fourier.phase n (p - q) x * Anderson2D.Fourier.phase n q x := by
    intro p q x
    have h1 : ∀ a b y : ZMod n, (ZMod.stdAddChar (a * y) : ℂ) =
        ZMod.stdAddChar ((a - b) * y) * ZMod.stdAddChar (b * y) := by
      intro a b y
      rw [← AddChar.map_add_eq_mul, ← add_mul, sub_add_cancel]
    simp only [Anderson2D.Fourier.phase, Prod.fst_sub, Prod.snd_sub]
    rw [h1 p.1 q.1, h1 p.2 q.2]
    ring
  have hprod : ∀ x, tubeInv (fun p => ∑ q, c (p - q) * h q) x =
      (∑ p, c p * Anderson2D.Fourier.phase n p x) * tubeInv h x := by
    intro x
    unfold tubeInv
    rw [mul_left_comm]
    congr 1
    rw [Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun p q => c p * Anderson2D.Fourier.phase n p x *
        (h q * Anderson2D.Fourier.phase n q x))]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Equiv.sum_comp (Equiv.subRight q) fun p => c p * Anderson2D.Fourier.phase n p x *
      (h q * Anderson2D.Fourier.phase n q x)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Equiv.subRight_apply, hph p q x]
    ring
  rw [hpar, hpar h, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [hprod, norm_mul, mul_pow]
  gcongr
  exact hM x

/-- The product with `ξ` truncated to `|p|_∞ ≤ 8 · 2^j` has norm at most `B₁ (1 + j) 2^j`, proof of
Lemma 32 [tube:elim]. -/
private theorem form_trunc (V : Site n → ℝ) {j : ℕ} (hj : j ≤ Nat.log 2 n) (h : Site n → ℂ) :
    ∑ p, ‖∑ q, (if lattice_shell (p - q) ≤ 8 * 2 ^ j then tubeXi V (p - q) else 0) * h q‖ ^ 2 ≤
      (tubeSupOne V * ((1 + j) * 2 ^ j)) ^ 2 * ∑ q, ‖h q‖ ^ 2 := by
  refine form_conv (fun p => if lattice_shell p ≤ 8 * 2 ^ j then tubeXi V p else 0) h fun x => ?_
  have hd : (0 : ℝ) < (1 + (j : ℝ)) * 2 ^ j := by positivity
  have h1 : tubeTrunc j V x / ((1 + (j : ℝ)) * 2 ^ j) ≤ tubeSupOne V :=
    le_ciSup (f := fun i : Fin (Nat.log 2 n + 1) × Site n =>
      tubeTrunc i.1 V i.2 / ((1 + (i.1 : ℝ)) * 2 ^ (i.1 : ℕ))) (Set.finite_range _).bddAbove
      (⟨j, by omega⟩, x)
  rw [div_le_iff₀ hd] at h1
  exact h1

/-- The coefficients of a real multiplier: `conj ξ̂(q - p) = ξ̂(p - q)`, §73.1 [tube:fourier]. -/
private theorem form_xi_star (V : Site n → ℝ) (p q : Site n) :
    star (tubeXi V (q - p)) = tubeXi V (p - q) := by
  have h : ∀ a x : Site n, star (Anderson2D.Fourier.phase n a x) =
      Anderson2D.Fourier.phase n (-a) x := by
    intro a x
    simp only [Anderson2D.Fourier.phase, star_mul', Prod.fst_neg, Prod.snd_neg, neg_mul,
      AddChar.map_neg_eq_conj, starRingEnd_apply]
  simp only [tubeXi, gridHat, star_mul', star_sum, h, neg_sub]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← starRingEnd_apply, Complex.conj_ofReal]

/-! ### The norms `H^t` -/

/-- The square of the norm `H^t`, §73.1 [tube:fourier]. -/
private theorem form_sob_sq (t : ℝ) (f : Site n → ℂ) :
    tubeSob t f ^ 2 = ∑ p, (1 + freqSq p) ^ t * ‖f p‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun p _ => mul_nonneg
    (Real.rpow_nonneg (zero_le_one.trans (form_weight p).1) _) (sq_nonneg _))

/-- The norm of the part of `f` in the band `i` against the norm `H^{5/8}` of this part, proof of
Lemma 32 [tube:elim]. -/
private theorem form_band_norm (f : Site n → ℂ) (i : ℕ) :
    Real.sqrt (∑ p, ‖if tubeBand p = i then f p else 0‖ ^ 2) ≤ ((4 : ℝ) ^ (-(5 / 16) : ℝ)) ^ i *
      Real.sqrt (∑ p, if tubeBand p = i then (1 + freqSq p) ^ (5 / 8 : ℝ) * ‖f p‖ ^ 2 else 0) := by
  have h0 : (0 : ℝ) ≤ ((4 : ℝ) ^ (-(5 / 16) : ℝ)) ^ i := by positivity
  rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with hp
  · have h1 : (((4 : ℝ) ^ (-(5 / 16) : ℝ)) ^ i) ^ 2 * ((4 : ℝ) ^ i) ^ (5 / 8 : ℝ) = 1 := by
      rw [form_pow, ← pow_mul, mul_comm i 2, pow_mul, ← mul_pow,
        ← Real.rpow_natCast ((4 : ℝ) ^ (-(5 / 16) : ℝ)) 2, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      norm_num
    have h2 : ((4 : ℝ) ^ i) ^ (5 / 8 : ℝ) ≤ (1 + freqSq p) ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (hp ▸ (form_weight p).2.1) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (((4 : ℝ) ^ (-(5 / 16) : ℝ)) ^ i))
    rw [h1] at h3
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) h3
  · simp

omit [NeZero n] in
/-- Cauchy–Schwarz for the pairing of two complex vectors, proof of Lemma 32 [tube:elim]. -/
private theorem form_pair_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    ‖∑ p, star (a p) * b p‖ ≤ Real.sqrt (∑ p, ‖a p‖ ^ 2) * Real.sqrt (∑ p, ‖b p‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The `ℓ¹` norm of the part of `f` in the bands below `j`, proof of Lemma 32 [tube:elim]. -/
private theorem form_l1 (f : Site n → ℂ) (j : ℕ) :
    ∑ p, (if tubeBand p + 3 ≤ j then ‖f p‖ else 0) ≤
      Real.sqrt (16 / ((4 : ℝ) ^ (3 / 8 : ℝ) - 1) * ((4 : ℝ) ^ (3 / 8 : ℝ)) ^ j) *
        tubeSob (5 / 8) f := by
  have hR : (1 : ℝ) < (4 : ℝ) ^ (3 / 8 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hw : ∀ p : Site n, 0 < 1 + freqSq p := fun p => zero_lt_one.trans_le (form_weight p).1
  have h1 : ∀ p : Site n, (if tubeBand p + 3 ≤ j then ‖f p‖ else 0) =
      (if tubeBand p + 3 ≤ j then (1 + freqSq p) ^ (-(5 / 16) : ℝ) else 0) *
        ((1 + freqSq p) ^ (5 / 16 : ℝ) * ‖f p‖) := by
    intro p
    split_ifs
    · rw [← mul_assoc, ← Real.rpow_add (hw p)]; norm_num
    · simp
  rw [Finset.sum_congr rfl fun p _ => h1 p]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have h2 : Real.sqrt (∑ p, ((1 + freqSq p) ^ (5 / 16 : ℝ) * ‖f p‖) ^ 2) = tubeSob (5 / 8) f := by
    unfold tubeSob
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun p _ => ?_)
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hw p).le]
    norm_num
  rw [h2]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  have h3 : ∀ i : ℕ, ∑ p : Site n, (if tubeBand p = i then
      (if tubeBand p + 3 ≤ j then (1 + freqSq p) ^ (-(5 / 16) : ℝ) else 0) ^ 2 else 0) ≤
        if i < j then 16 * ((4 : ℝ) ^ (3 / 8 : ℝ)) ^ i else 0 := by
    intro i
    split_ifs with hi
    · have h4 : ∀ p ∈ Finset.univ.filter fun p : Site n => tubeBand p = i,
          (if tubeBand p + 3 ≤ j then (1 + freqSq p) ^ (-(5 / 16) : ℝ) else 0) ^ 2 ≤
            ((4 : ℝ) ^ (-(5 / 8) : ℝ)) ^ i := by
        intro p hp
        have hp' := (Finset.mem_filter.1 hp).2
        split_ifs
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (hw p).le, ← form_pow]
          have h5 := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 4 ^ i by positivity)
            (hp' ▸ (form_weight p).2.1) (show -(5 / 8 : ℝ) ≤ 0 by norm_num)
          refine le_trans (le_of_eq ?_) h5
          norm_num
        · rw [zero_pow two_ne_zero]; positivity
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_card_nsmul _ _ _ h4).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (form_band_card i) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← mul_pow, ← Real.rpow_one_add' (by norm_num) (by norm_num)]
      norm_num
    · refine (Finset.sum_eq_zero fun p _ => ?_).le
      split_ifs with h5 h6
      · omega
      · simp
      · rfl
  rw [form_split]
  refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range j) (fun i hi =>
    Finset.mem_range.2 (Finset.mem_filter.1 hi).2) fun _ _ _ => by positivity).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq hR.ne', div_mul_eq_mul_div, mul_div_assoc]
  have : 0 < (4 : ℝ) ^ (3 / 8 : ℝ) - 1 := by linarith
  gcongr
  linarith

/-! ### The entries of the three matrices -/

/-- On the output band `j` a row of `C₁` is a row of the truncated multiplier applied to the part of
the vector in the bands at most `j - 3`, proof of Lemma 32 [tube:elim]. -/
private theorem form_raise_row (V : Site n → ℝ) {j : ℕ} {p : Site n} (hp : tubeBand p = j)
    (q : Site n) (z : ℂ) : tubeRaise V p q * z =
      (if lattice_shell (p - q) ≤ 8 * 2 ^ j then tubeXi V (p - q) else 0) *
        (if tubeBand q + 3 ≤ j then z else 0) := by
  simp only [tubeRaise, Matrix.of_apply, hp]
  by_cases h : tubeBand q + 3 ≤ j
  · have h3 : lattice_shell (p - q) ≤ 8 * 2 ^ j := by
      have g1 := form_band_lt hp.le
      have g2 := form_band_lt (show tubeBand q ≤ j by omega)
      have g3 := form_shell_sub p q
      rw [pow_succ] at g1 g2; omega
    simp only [ite_eq_left h, ite_eq_left h3]
  · simp only [ite_eq_right h, zero_mul, mul_zero]

/-- An entry of `J` is `ξ̂(p - q)` if the bands differ by at most two, and zero otherwise, proof of
Lemma 32 [tube:elim]. -/
private theorem form_near_entry (V : Site n → ℝ) (p q : Site n) : tubeNear V p q =
    if tubeBand p < tubeBand q + 3 ∧ tubeBand q < tubeBand p + 3 then tubeXi V (p - q) else 0 := by
  have h : tubeNear V p q = tubeXi V (p - q) - (if tubeBand q + 3 ≤ tubeBand p then
      tubeXi V (p - q) else 0) - star (if tubeBand p + 3 ≤ tubeBand q then
        tubeXi V (q - p) else 0) := by
    simp only [tubeNear, tubeRaise, Matrix.sub_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [h]
  by_cases h1 : tubeBand q + 3 ≤ tubeBand p
  · have h2 : ¬tubeBand p + 3 ≤ tubeBand q := by omega
    have h3 : ¬(tubeBand p < tubeBand q + 3 ∧ tubeBand q < tubeBand p + 3) := by omega
    simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, star_zero, sub_self]
  · by_cases h2 : tubeBand p + 3 ≤ tubeBand q
    · have h3 : ¬(tubeBand p < tubeBand q + 3 ∧ tubeBand q < tubeBand p + 3) := by omega
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, form_xi_star, sub_zero, sub_self]
    · have h3 : tubeBand p < tubeBand q + 3 ∧ tubeBand q < tubeBand p + 3 := by omega
      simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, star_zero, sub_zero]

/-- The block of `J` between two bands that differ by at most two, proof of Lemma 32
[tube:elim]. -/
private theorem form_near_block (V : Site n → ℝ) (f g : Site n → ℂ) {i j : ℕ}
    (hi : i ≤ Nat.log 2 n) (hj : j ≤ Nat.log 2 n) (h1 : i < j + 3) (h2 : j < i + 3) :
    ‖∑ p, star (if tubeBand p = i then f p else 0) *
        ∑ q, tubeNear V p q * (if tubeBand q = j then g q else 0)‖ ≤
      tubeSupOne V * ((1 + (max i j : ℕ)) * 2 ^ max i j) *
        (Real.sqrt (∑ p, ‖if tubeBand p = i then f p else 0‖ ^ 2) *
          Real.sqrt (∑ q, ‖if tubeBand q = j then g q else 0‖ ^ 2)) := by
  have hB := (form_sup_nonneg V).1
  have hrow : ∀ p, star (if tubeBand p = i then f p else 0) *
        ∑ q, tubeNear V p q * (if tubeBand q = j then g q else 0) =
      star (if tubeBand p = i then f p else 0) *
        ∑ q, (if lattice_shell (p - q) ≤ 8 * 2 ^ max i j then tubeXi V (p - q) else 0) *
          (if tubeBand q = j then g q else 0) := by
    intro p
    by_cases hp : tubeBand p = i
    · congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : tubeBand q = j
      · have h3 : tubeBand p < tubeBand q + 3 ∧ tubeBand q < tubeBand p + 3 := by omega
        have h4 : lattice_shell (p - q) ≤ 8 * 2 ^ max i j := by
          have g1 := form_band_lt (hp.le.trans (le_max_left i j))
          have g2 := form_band_lt (hq.le.trans (le_max_right i j))
          have g3 := form_shell_sub p q
          rw [pow_succ] at g1 g2; omega
        rw [form_near_entry, ite_eq_left h3, ite_eq_left h4]
      · rw [ite_eq_right hq, mul_zero, mul_zero]
    · rw [ite_eq_right hp, star_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun p _ => hrow p]
  refine (form_pair_le _ _).trans ?_
  have h3 := Real.sqrt_le_sqrt (form_trunc V (max_le hi hj)
    fun q => if tubeBand q = j then g q else 0)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h3
  refine (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)).trans_eq ?_
  ring

/-- The entry with the intermediate index in the band `j` vanishes unless both frequencies are at
least three bands below `j`, and is at most `B₂ (1 + j) 2^{-j}`, proof of Lemma 32
[tube:elim]. -/
private theorem form_entry_le (V : Site n → ℝ) {j : ℕ} (hj : j ≤ Nat.log 2 n) (p p' : Site n) :
    ‖tubeEntry j V p p'‖ ≤ if tubeBand p + 3 ≤ j ∧ tubeBand p' + 3 ≤ j then
      tubeSupTwo V * ((1 + j) * (2 ^ j)⁻¹) else 0 := by
  split_ifs with h
  · have h1 : 2 ^ j * ‖tubeEntry j V p p'‖ / (1 + (j : ℝ)) ≤ tubeSupTwo V :=
      le_ciSup (f := fun i : Fin (Nat.log 2 n + 1) × Site n × Site n =>
        2 ^ (i.1 : ℕ) * ‖tubeEntry i.1 V i.2.1 i.2.2‖ / (1 + (i.1 : ℝ)))
        (Set.finite_range _).bddAbove (⟨j, by omega⟩, p, p')
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ h2, mul_comm]
    exact h1
  · have h1 : ¬tubeBand p + 3 ≤ j ∨ ¬tubeBand p' + 3 ≤ j := not_and_or.1 h
    have h2 : tubeEntry j V p p' = 0 := by
      unfold tubeEntry
      have h3 : ∀ q : Site n, (if tubeBand q = j then star (tubeRaise V q p) *
          (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) * tubeRaise V q p' else 0) = 0 := by
        intro q
        by_cases hq : tubeBand q = j
        · rcases h1 with h1 | h1 <;> simp [tubeRaise, hq, h1]
        · exact ite_eq_right hq
      by_cases h4 : p = p'
      · subst h4
        have h5 : ¬tubeBand p + 3 ≤ j := or_self_iff.1 h1
        rw [Finset.sum_congr rfl fun q _ => h3 q]
        simp [h5]
      · rw [Finset.sum_congr rfl fun q _ => h3 q]
        simp [h4]
    rw [h2, norm_zero]

/-- The centred matrix with the intermediate index off `|q|_∞ < 2^e` is the sum of the centred
matrices of the bands from `e` on, proof of Lemma 32 [tube:elim]. -/
private theorem form_quad_bands (e : ℕ) (V : Site n → ℝ) (p p' : Site n) :
    tubeQuad (2 ^ e) V p p' = ∑ j ∈ Finset.range (Nat.log 2 n + 1),
      if e ≤ j then tubeEntry j V p p' else 0 := by
  have hcond : ∀ q : Site n, tubeBand p + 3 ≤ tubeBand q →
      (2 ^ e ≤ lattice_shell q ↔ e ≤ tubeBand q) := by
    intro q hq
    refine (Nat.le_log_iff_pow_le (by norm_num) fun h0 => ?_).symm
    rw [tubeBand, tubeBand, h0, Nat.log_zero_right] at hq
    omega
  have hsum : ∀ {M : Type} [AddCommMonoid M] (F : Site n → M),
      (∀ q, ¬tubeBand p + 3 ≤ tubeBand q → F q = 0) →
      ∑ q, (if 2 ^ e ≤ lattice_shell q then F q else 0) =
        ∑ j ∈ Finset.range (Nat.log 2 n + 1), if e ≤ j then
          ∑ q, (if tubeBand q = j then F q else 0) else 0 := by
    intro M _ F hF
    rw [form_split]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : e ≤ j
    · rw [ite_eq_left he]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : tubeBand q = j
      · rw [ite_eq_left hq, ite_eq_left hq]
        by_cases h3 : tubeBand p + 3 ≤ tubeBand q
        · rw [ite_eq_left ((hcond q h3).2 (hq ▸ he))]
        · rw [hF q h3, ite_self]
      · rw [ite_eq_right hq, ite_eq_right hq]
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hq : tubeBand q = j
      · rw [ite_eq_left hq]
        by_cases h3 : tubeBand p + 3 ≤ tubeBand q
        · rw [ite_eq_right fun h4 => he (hq ▸ (hcond q h3).1 h4)]
        · rw [hF q h3, ite_self]
      · rw [ite_eq_right hq]
  have h1 := hsum (fun q => star (tubeRaise V q p) * (((1 + gridSymbol q)⁻¹ : ℝ) : ℂ) *
    tubeRaise V q p') fun q hq => by simp [tubeRaise, hq]
  have h2 : tubeMean (2 ^ e) p = ∑ j ∈ Finset.range (Nat.log 2 n + 1), if e ≤ j then
      ∑ q : Site n, (if tubeBand q = j ∧ tubeBand p + 3 ≤ j then (1 + gridSymbol q)⁻¹ else 0)
        else 0 := by
    have h3 := hsum (fun q => if tubeBand p + 3 ≤ tubeBand q then (1 + gridSymbol q)⁻¹ else 0)
      fun q hq => ite_eq_right hq
    simp only [tubeMean, ite_and]
    rw [h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : e ≤ j
    · rw [ite_eq_left he, ite_eq_left he]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : tubeBand q = j
      · rw [ite_eq_left hq, ite_eq_left hq, hq]
      · rw [ite_eq_right hq, ite_eq_right hq]
    · rw [ite_eq_right he, ite_eq_right he]
  simp only [tubeQuad, Matrix.of_apply]
  rw [h1, h2]
  by_cases hp : p = p'
  · rw [ite_eq_left hp, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : e ≤ j
    · simp only [ite_eq_left he, tubeEntry, ite_eq_left hp]
    · simp only [ite_eq_right he, Complex.ofReal_zero, sub_zero]
  · rw [ite_eq_right hp, sub_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : e ≤ j
    · simp only [ite_eq_left he, tubeEntry, ite_eq_right hp, sub_zero]
    · simp only [ite_eq_right he]

/-- The form of the centred matrix of the band `j`, proof of Lemma 32 [tube:elim]. -/
private theorem form_entry_form (V : Site n → ℝ) (f g : Site n → ℂ) {j : ℕ}
    (hj : j ≤ Nat.log 2 n) :
    ‖∑ p, star (f p) * ∑ q, tubeEntry j V p q * g q‖ ≤
      16 / ((4 : ℝ) ^ (3 / 8 : ℝ) - 1) * tubeSupTwo V *
        ((1 + j) * ((4 : ℝ) ^ (-(1 / 8) : ℝ)) ^ j) * (tubeSob (5 / 8) f * tubeSob (5 / 8) g) := by
  have hB := (form_sup_nonneg V).2
  have hR : (1 : ℝ) < (4 : ℝ) ^ (3 / 8 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hR0 : 0 < (4 : ℝ) ^ (3 / 8 : ℝ) - 1 := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = tubeSupTwo V * ((1 + j) * (2 ^ j)⁻¹) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have h1 : ‖∑ p, star (f p) * ∑ q, tubeEntry j V p q * g q‖ ≤
      E * ((∑ p, if tubeBand p + 3 ≤ j then ‖f p‖ else 0) *
        ∑ q, if tubeBand q + 3 ≤ j then ‖g q‖ else 0) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, norm_star, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have h2 := form_entry_le V hj p q
    rw [← hE] at h2
    rw [norm_mul]
    by_cases hp : tubeBand p + 3 ≤ j
    · by_cases hq : tubeBand q + 3 ≤ j
      · rw [ite_eq_left ⟨hp, hq⟩] at h2
        rw [ite_eq_left hp, ite_eq_left hq]
        calc _ ≤ ‖f p‖ * (E * ‖g q‖) := by gcongr
          _ = _ := by ring
      · rw [ite_eq_right fun h => hq h.2] at h2
        rw [le_antisymm h2 (norm_nonneg _), ite_eq_right hq]; simp
    · rw [ite_eq_right fun h => hp h.1] at h2
      rw [le_antisymm h2 (norm_nonneg _), ite_eq_right hp]; simp
  refine h1.trans ?_
  have hS : ∀ h : Site n → ℂ, 0 ≤ tubeSob (5 / 8) h := fun h => Real.sqrt_nonneg _
  have h3 : (∑ p, if tubeBand p + 3 ≤ j then ‖f p‖ else 0) *
      (∑ q, if tubeBand q + 3 ≤ j then ‖g q‖ else 0) ≤
        16 / ((4 : ℝ) ^ (3 / 8 : ℝ) - 1) * ((4 : ℝ) ^ (3 / 8 : ℝ)) ^ j *
          (tubeSob (5 / 8) f * tubeSob (5 / 8) g) := by
    refine (mul_le_mul (form_l1 f j) (form_l1 g j) (Finset.sum_nonneg fun q _ => ?_)
      (mul_nonneg (Real.sqrt_nonneg _) (hS f))).trans_eq ?_
    · split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    · rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
  have h4 : ((2 : ℝ) ^ j)⁻¹ * ((4 : ℝ) ^ (3 / 8 : ℝ)) ^ j = ((4 : ℝ) ^ (-(1 / 8) : ℝ)) ^ j := by
    have h5 : (2 : ℝ)⁻¹ = (4 : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    rw [← inv_pow, ← mul_pow, h5, ← Real.rpow_add (by norm_num)]
    norm_num
  refine (mul_le_mul_of_nonneg_left h3 hE0).trans_eq ?_
  rw [hE, ← h4]
  ring

end

/-! ### The variable `B` -/

/-- `B` is a continuous function of the array, at least one. -/
theorem tubeB_continuous (n : ℕ) [NeZero n] :
    Continuous (tubeB : (Site n → ℝ) → ℝ) ∧ ∀ V : Site n → ℝ, 1 ≤ tubeB V := by
  have hxi : ∀ p : Site n, Continuous fun V : Site n → ℝ => tubeXi V p := by
    intro p
    unfold tubeXi gridHat
    fun_prop
  have hraise : ∀ p q : Site n, Continuous fun V : Site n → ℝ => tubeRaise V p q := by
    intro p q
    simp only [tubeRaise, Matrix.of_apply]
    split_ifs
    · exact hxi _
    · exact continuous_const
  have hsup : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → (Site n → ℝ) → ℝ),
      (∀ i, Continuous (F i)) → Continuous fun V => ⨆ i, F i V := by
    intro ι _ _ F hF
    simp only [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun i _ => hF i
  have h1 : Continuous (tubeSupOne : (Site n → ℝ) → ℝ) := by
    refine hsup _ fun i => Continuous.div_const ?_ _
    unfold tubeTrunc
    refine (continuous_finsetSum _ fun p _ => Continuous.mul ?_ continuous_const).norm
    split_ifs
    · exact hxi _
    · exact continuous_const
  have h2 : Continuous (tubeSupTwo : (Site n → ℝ) → ℝ) := by
    refine hsup _ fun i => Continuous.div_const (continuous_const.mul (Continuous.norm ?_)) _
    unfold tubeEntry
    refine (continuous_finsetSum _ fun q _ => ?_).sub continuous_const
    split_ifs
    · exact ((hraise _ _).star.mul continuous_const).mul (hraise _ _)
    · exact continuous_const
  refine ⟨(continuous_const.add h1).add h2, fun V => ?_⟩
  have h3 := form_sup_nonneg V
  unfold tubeB
  linarith [h3.1, h3.2]

/-- The tail `P(B > t) ≤ C e^{-ct}` of Lemma 32 [tube:elim]. -/
theorem tubeB_tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℝ),
    noiseLaw n {V | t < tubeB V} ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h1⟩ := tubeSupOne_tail
  obtain ⟨c₂, C₂, hc₂, hC₂, h2⟩ := tubeSupTwo_tail
  obtain ⟨c, hc⟩ : ∃ c, c = min c₁ c₂ / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; have := lt_min hc₁ hc₂; positivity
  have e1 : 2 * c ≤ c₁ := by rw [hc]; linarith [min_le_left c₁ c₂]
  have e2 : 2 * c ≤ c₂ := by rw [hc]; linarith [min_le_right c₁ c₂]
  refine ⟨c, (C₁ * Real.exp (2 * c) + C₂ + 1) * Real.exp c, hc0, by positivity, ?_⟩
  intro n _ t
  have : IsProbabilityMeasure (noiseLaw n) := by
    unfold noiseLaw
    infer_instance
  rcases le_total t 1 with ht | ht
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, ← Real.exp_add]
    have h3 : 1 ≤ Real.exp (c + -c * t) := Real.one_le_exp (by nlinarith)
    have h4 : 1 ≤ C₁ * Real.exp (2 * c) + C₂ + 1 := by
      have : 0 ≤ C₁ * Real.exp (2 * c) := by positivity
      linarith
    nlinarith
  · obtain ⟨s, hs⟩ : ∃ s, s = (t - 1) / 2 := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hs]; linarith
    have hst : t = 2 * s + 1 := by rw [hs]; ring
    have hsub : {V : Site n → ℝ | t < tubeB V} ⊆
        {V | s < tubeSupOne V} ∪ {V | s < tubeSupTwo V} := by
      intro V hV
      by_contra hcon
      have h3 : t < tubeB V := hV
      have h4 : tubeSupOne V ≤ s := not_lt.1 fun h => hcon (Or.inl h)
      have h5 : tubeSupTwo V ≤ s := not_lt.1 fun h => hcon (Or.inr h)
      unfold tubeB at h3
      linarith
    refine ((measure_mono hsub).trans (measure_union_le _ _)).trans
      ((add_le_add (h1 n s hs0) (h2 n s hs0)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 : Real.exp (-c₁ * s ^ 2) ≤ Real.exp (2 * c) * (Real.exp c * Real.exp (-c * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [hst]
      nlinarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg s), sq_nonneg (s - 1)]
    have k2 : Real.exp (-c₂ * s) ≤ Real.exp c * Real.exp (-c * t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [hst]
      nlinarith [mul_le_mul_of_nonneg_right e2 hs0]
    have k3 : 0 ≤ Real.exp c * Real.exp (-c * t) := by positivity
    calc C₁ * Real.exp (-c₁ * s ^ 2) + C₂ * Real.exp (-c₂ * s)
        ≤ C₁ * (Real.exp (2 * c) * (Real.exp c * Real.exp (-c * t))) +
            C₂ * (Real.exp c * Real.exp (-c * t)) := by gcongr
      _ ≤ _ := by nlinarith

/-- `B(V + δ) ≤ C B(V)` for `‖δ‖₂ ≤ 1`, Lemma 32 [tube:elim]. -/
theorem tubeB_shift : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (V δ : Site n → ℝ),
    ∑ x, δ x ^ 2 ≤ 1 → tubeB (fun x => V x + δ x) ≤ C * tubeB V := by
  obtain ⟨C₁, hC₁, h1⟩ := tubeSupOne_shift
  obtain ⟨C₂, hC₂, h2⟩ := tubeSupTwo_shift
  refine ⟨1 + C₁ + C₂, by linarith, fun n _ V δ hδ => ?_⟩
  have a1 := h1 n V δ hδ
  have a2 := h2 n V δ hδ
  obtain ⟨a3, a4⟩ := form_sup_nonneg V
  unfold tubeB
  nlinarith [mul_nonneg hC₁.le a3, mul_nonneg hC₁.le a4, mul_nonneg hC₂.le a4]

/-! ### The three form bounds -/

/-- `D⁻¹C₁` is bounded from `ℓ²` to `H^{3/4}` by `B`, proof of Lemma 32 [tube:elim]. -/
theorem tubeRaise_le : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (V : Site n → ℝ) (f : Site n → ℂ),
    tubeSob (3 / 4) ((tubeInvD n * tubeRaise V).mulVec f) ≤ C * tubeB V * tubeSob 0 f := by
  obtain ⟨S, hS, hsum⟩ := form_geom 2 (show 0 < (4 : ℝ) ^ (-(1 / 4) : ℝ) by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  refine ⟨Real.sqrt S, Real.sqrt_pos.2 hS, fun n _ V f => ?_⟩
  obtain ⟨hB1, hB2⟩ := form_sup_nonneg V
  have hB : tubeSupOne V ≤ tubeB V := by unfold tubeB; linarith
  have h0 : tubeSob 0 f ^ 2 = ∑ q, ‖f q‖ ^ 2 := by
    rw [form_sob_sq]
    simp only [Real.rpow_zero, one_mul]
  have hent : ∀ p, (tubeInvD n * tubeRaise V).mulVec f p =
      (((1 + gridSymbol p)⁻¹ : ℝ) : ℂ) * ∑ q, tubeRaise V p q * f q := by
    intro p
    simp only [tubeInvD, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Finset.mul_sum, mul_assoc]
  have hpt : ∀ p : Site n, (1 + freqSq p) ^ (3 / 4 : ℝ) *
      ‖(tubeInvD n * tubeRaise V).mulVec f p‖ ^ 2 ≤
        ((4 : ℝ) ^ tubeBand p) ^ (-(5 / 4) : ℝ) * ‖∑ q, tubeRaise V p q * f q‖ ^ 2 := by
    intro p
    obtain ⟨w1, w2, w3, w4, -⟩ := form_weight p
    have hw : 0 < 1 + freqSq p := by linarith
    rw [hent, norm_mul, Complex.norm_real, Real.norm_of_nonneg w3, mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc _ ≤ (1 + freqSq p) ^ (3 / 4 : ℝ) * ((1 + freqSq p)⁻¹) ^ 2 := by gcongr
      _ = (1 + freqSq p) ^ (-(5 / 4) : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hw.le,
            ← Real.rpow_add hw]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) w2 (by norm_num)
  have hband : ∀ j ∈ Finset.range (Nat.log 2 n + 1), (∑ p : Site n, if tubeBand p = j then
      (1 + freqSq p) ^ (3 / 4 : ℝ) * ‖(tubeInvD n * tubeRaise V).mulVec f p‖ ^ 2 else 0) ≤
        (1 + (j : ℝ)) ^ 2 * ((4 : ℝ) ^ (-(1 / 4) : ℝ)) ^ j * (tubeSupOne V * tubeSob 0 f) ^ 2 := by
    intro j hj
    have hj' : j ≤ Nat.log 2 n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 : ∀ p : Site n, (if tubeBand p = j then (1 + freqSq p) ^ (3 / 4 : ℝ) *
        ‖(tubeInvD n * tubeRaise V).mulVec f p‖ ^ 2 else 0) ≤ ((4 : ℝ) ^ j) ^ (-(5 / 4) : ℝ) *
          ‖∑ q, (if lattice_shell (p - q) ≤ 8 * 2 ^ j then tubeXi V (p - q) else 0) *
            (if tubeBand q + 3 ≤ j then f q else 0)‖ ^ 2 := by
      intro p
      split_ifs with hp
      · refine (hpt p).trans_eq ?_
        rw [Finset.sum_congr rfl fun q _ => form_raise_row V hp q (f q), hp]
      · positivity
    refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ q, ‖if tubeBand q + 3 ≤ j then f q else 0‖ ^ 2 ≤ tubeSob 0 f ^ 2 := by
      rw [h0]
      refine Finset.sum_le_sum fun q _ => ?_
      split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_pow two_ne_zero]; positivity
    have h3 : ((4 : ℝ) ^ j) ^ (-(5 / 4) : ℝ) * (2 ^ j) ^ 2 = ((4 : ℝ) ^ (-(1 / 4) : ℝ)) ^ j := by
      have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4, form_pow, ← mul_pow, ← Real.rpow_add_one (by norm_num)]
      norm_num
    calc _ ≤ ((4 : ℝ) ^ j) ^ (-(5 / 4) : ℝ) *
          ((tubeSupOne V * ((1 + j) * 2 ^ j)) ^ 2 * tubeSob 0 f ^ 2) := by
          gcongr
          exact (form_trunc V hj' _).trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      _ = _ := by rw [← h3]; ring
  have hs0 : 0 ≤ tubeSob 0 f := Real.sqrt_nonneg _
  have hB0 : 0 ≤ tubeB V := hB1.trans hB
  rw [tubeSob, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [form_split]
  refine (Finset.sum_le_sum hband).trans ?_
  rw [← Finset.sum_mul]
  calc _ ≤ S * (tubeB V * tubeSob 0 f) ^ 2 := by
        gcongr
        exact hsum _
    _ = _ := by rw [mul_assoc (Real.sqrt S), mul_pow (Real.sqrt S), Real.sq_sqrt hS.le]

/-- `J` is bounded from `H^{5/8}` to `H^{-5/8}` by `B`, proof of Lemma 32 [tube:elim]. -/
theorem tubeNear_le : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (V : Site n → ℝ) (f g : Site n → ℂ),
    ‖star f ⬝ᵥ (tubeNear V).mulVec g‖ ≤
      C * tubeB V * tubeSob (5 / 8) f * tubeSob (5 / 8) g := by
  obtain ⟨S, hS, hsum⟩ := form_geom 1 (show 0 < (4 : ℝ) ^ (-(1 / 8) : ℝ) by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (4 : ℝ) ^ (-(5 / 16) : ℝ) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ ≤ 1 := by
    rw [hσ]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hσ2 : 2 * σ ^ 2 = (4 : ℝ) ^ (-(1 / 8) : ℝ) := by
    have h5 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    nth_rewrite 1 [h5]
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have hblock : ∀ i j : ℕ, i < j + 3 → j < i + 3 →
      (1 + ((max i j : ℕ) : ℝ)) * 2 ^ max i j * (σ ^ i * σ ^ j) ≤ S / σ ^ 2 := by
    intro i j h1 h2
    obtain ⟨m, hm⟩ : ∃ m, m = max i j := ⟨_, rfl⟩
    rw [← hm, le_div_iff₀ (by positivity)]
    have h3 : σ ^ i * σ ^ j * σ ^ 2 ≤ (σ ^ 2) ^ m := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      exact pow_le_pow_of_le_one hσ0.le hσ1 (by omega)
    have h4 := hsum {m}
    rw [Finset.sum_singleton, pow_one, ← hσ2, mul_pow] at h4
    calc _ = (1 + (m : ℝ)) * 2 ^ m * (σ ^ i * σ ^ j * σ ^ 2) := by ring
      _ ≤ (1 + (m : ℝ)) * 2 ^ m * (σ ^ 2) ^ m := by gcongr
      _ ≤ S := by rw [mul_assoc]; exact h4
  refine ⟨5 * (S / σ ^ 2), by positivity, fun n _ V f g => ?_⟩
  obtain ⟨hB1, hB2⟩ := form_sup_nonneg V
  have hB : tubeSupOne V ≤ tubeB V := by unfold tubeB; linarith
  obtain ⟨N, hN⟩ : ∃ N : (Site n → ℂ) → ℕ → ℝ, ∀ h i, N h i = Real.sqrt (∑ p,
    if tubeBand p = i then (1 + freqSq p) ^ (5 / 8 : ℝ) * ‖h p‖ ^ 2 else 0) := ⟨_, fun _ _ => rfl⟩
  have hN0 : ∀ h i, 0 ≤ N h i := fun h i => by rw [hN]; exact Real.sqrt_nonneg _
  have hNs : ∀ h, ∑ i ∈ Finset.range (Nat.log 2 n + 1), N h i ^ 2 = tubeSob (5 / 8) h ^ 2 := by
    intro h
    rw [form_sob_sq, form_split]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hN]
    refine Real.sq_sqrt (Finset.sum_nonneg fun p _ => ?_)
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (form_weight p).1) _) (sq_nonneg _)
    · exact le_rfl
  obtain ⟨L, hL⟩ : ∃ L, L = Finset.range (Nat.log 2 n + 1) := ⟨_, rfl⟩
  have hLm : ∀ i ∈ L, i ≤ Nat.log 2 n := fun i hi => by
    rw [hL] at hi
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hform : star f ⬝ᵥ (tubeNear V).mulVec g = ∑ i ∈ L, ∑ j ∈ L,
      ∑ p, star (if tubeBand p = i then f p else 0) *
        ∑ q, tubeNear V p q * (if tubeBand q = j then g q else 0) := by
    have e1 : ∀ p, ∑ j ∈ L, ∑ q, tubeNear V p q * (if tubeBand q = j then g q else 0) =
        ∑ q, tubeNear V p q * g q := by
      intro p
      rw [form_split, hL]
      simp only [mul_ite, mul_zero]
    have e2 : ∀ i, ∑ j ∈ L, ∑ p, star (if tubeBand p = i then f p else 0) *
        ∑ q, tubeNear V p q * (if tubeBand q = j then g q else 0) =
          ∑ p, if tubeBand p = i then star (f p) * ∑ q, tubeNear V p q * g q else 0 := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum, e1]
      split_ifs
      · rfl
      · rw [star_zero, zero_mul]
    rw [Finset.sum_congr rfl fun i _ => e2 i, hL, ← form_split]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  have hterm : ∀ i ∈ L, ∀ j ∈ L, ‖∑ p, star (if tubeBand p = i then f p else 0) *
      ∑ q, tubeNear V p q * (if tubeBand q = j then g q else 0)‖ ≤
        if i < j + 3 ∧ j < i + 3 then tubeB V * (S / σ ^ 2) * (N f i * N g j) else 0 := by
    intro i hi j hj
    split_ifs with hij
    · refine (form_near_block V f g (hLm i hi) (hLm j hj) hij.1 hij.2).trans ?_
      have k1 := form_band_norm f i
      have k2 := form_band_norm g j
      rw [← hN, ← hσ] at k1 k2
      have k3 := hN0 f i
      have k4 := hN0 g j
      have k7 : 0 ≤ tubeB V := hB1.trans hB
      calc _ ≤ tubeB V * ((1 + (max i j : ℕ)) * 2 ^ max i j) *
            ((σ ^ i * N f i) * (σ ^ j * N g j)) := by gcongr
        _ = tubeB V * ((1 + ((max i j : ℕ) : ℝ)) * 2 ^ max i j * (σ ^ i * σ ^ j)) *
            (N f i * N g j) := by ring
        _ ≤ _ := by
            have k5 := hblock i j hij.1 hij.2
            gcongr
    · refine (norm_eq_zero.2 (Finset.sum_eq_zero fun p _ => ?_)).le
      by_cases hp : tubeBand p = i
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => ?_)
        by_cases hq : tubeBand q = j
        · rw [form_near_entry, hp, hq, ite_eq_right hij, zero_mul]
        · rw [ite_eq_right hq, mul_zero]
      · rw [ite_eq_right hp, star_zero, zero_mul]
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ),
      P = (L ×ˢ L).filter fun x => x.1 < x.2 + 3 ∧ x.2 < x.1 + 3 := ⟨_, rfl⟩
  have hcount : ∀ i : ℕ, ((L.filter fun j => i < j + 3 ∧ j < i + 3).card : ℝ) ≤ 5 := by
    intro i
    have h1 : (L.filter fun j => i < j + 3 ∧ j < i + 3) ⊆ Finset.Icc (i - 2) (i + 2) := by
      intro j hj
      have := (Finset.mem_filter.1 hj).2
      exact Finset.mem_Icc.2 (by omega)
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc] at h2
    have h3 : (L.filter fun j => i < j + 3 ∧ j < i + 3).card ≤ 5 := by omega
    exact_mod_cast h3
  have hP1 : ∑ x ∈ P, N f x.1 ^ 2 ≤ 5 * tubeSob (5 / 8) f ^ 2 := by
    rw [hP, Finset.sum_filter, Finset.sum_product, ← hNs, ← hL, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcount i) (sq_nonneg _)
  have hP2 : ∑ x ∈ P, N g x.2 ^ 2 ≤ 5 * tubeSob (5 / 8) g ^ 2 := by
    rw [hP, Finset.sum_filter, Finset.sum_product, Finset.sum_comm, ← hNs, ← hL, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [and_comm (b := j < _)]
    exact hcount j
  have hs : ∀ h : Site n → ℂ, 0 ≤ tubeSob (5 / 8) h := fun h => Real.sqrt_nonneg _
  have hB0 : 0 ≤ tubeB V := hB1.trans hB
  have hPs : ∑ x ∈ P, N f x.1 * N g x.2 ≤ 5 * (tubeSob (5 / 8) f * tubeSob (5 / 8) g) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ((mul_le_mul (Real.sqrt_le_sqrt hP1)
      (Real.sqrt_le_sqrt hP2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (hs f),
      Real.sqrt_sq (hs g), mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]
  rw [hform]
  calc _ ≤ ∑ i ∈ L, ∑ j ∈ L, if i < j + 3 ∧ j < i + 3 then
        tubeB V * (S / σ ^ 2) * (N f i * N g j) else 0 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hterm i hi j hj))
    _ = tubeB V * (S / σ ^ 2) * ∑ x ∈ P, N f x.1 * N g x.2 := by
        rw [hP, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_ite, mul_zero]
    _ ≤ tubeB V * (S / σ ^ 2) * (5 * (tubeSob (5 / 8) f * tubeSob (5 / 8) g)) := by gcongr
    _ = _ := by ring

/-- The centred matrix with the intermediate index off `|q|_∞ < N`, for a dyadic `N = 2^e`, is
bounded from `H^{5/8}` to `H^{-5/8}` by `N^{-1/8} B`, proof of Lemma 32 [tube:elim]; `N = 1` is the
bound of `Z`. -/
theorem tubeQuad_le : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (e : ℕ) (V : Site n → ℝ)
    (f g : Site n → ℂ), ‖star f ⬝ᵥ (tubeQuad (2 ^ e) V).mulVec g‖ ≤
      C * (2 ^ e : ℝ) ^ (-(1 / 8) : ℝ) * tubeB V * tubeSob (5 / 8) f * tubeSob (5 / 8) g := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (2 : ℝ) ^ (-(1 / 8) : ℝ) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by
    rw [hρ]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hρ2 : (4 : ℝ) ^ (-(1 / 8) : ℝ) = ρ * ρ := by
    rw [hρ, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  obtain ⟨S, hS, hsum⟩ := form_geom 1 hρ0 hρ1
  have hR : (1 : ℝ) < (4 : ℝ) ^ (3 / 8 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 / ((4 : ℝ) ^ (3 / 8 : ℝ) - 1) := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]; exact div_pos (by norm_num) (by linarith)
  refine ⟨K * S, by positivity, fun n _ e V f g => ?_⟩
  obtain ⟨hB1, hB2⟩ := form_sup_nonneg V
  have hB : tubeSupTwo V ≤ tubeB V := by unfold tubeB; linarith
  have hB0 : 0 ≤ tubeB V := hB2.trans hB
  have hs : ∀ h : Site n → ℂ, 0 ≤ tubeSob (5 / 8) h := fun h => Real.sqrt_nonneg _
  have hs2 := mul_nonneg (hs f) (hs g)
  have he : ((2 : ℝ) ^ e) ^ (-(1 / 8) : ℝ) = ρ ^ e := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hform : star f ⬝ᵥ (tubeQuad (2 ^ e) V).mulVec g =
      ∑ j ∈ Finset.range (Nat.log 2 n + 1), if e ≤ j then
        ∑ p, star (f p) * ∑ q, tubeEntry j V p q * g q else 0 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, form_quad_bands, Finset.sum_mul]
    have e1 : ∀ p, ∑ q, ∑ j ∈ Finset.range (Nat.log 2 n + 1),
        (if e ≤ j then tubeEntry j V p q else 0) * g q =
          ∑ j ∈ Finset.range (Nat.log 2 n + 1), if e ≤ j then ∑ q, tubeEntry j V p q * g q
            else 0 := by
      intro p
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rfl
      · simp
    simp only [e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Finset.mul_sum]
    · simp
  have hterm : ∀ j ∈ Finset.range (Nat.log 2 n + 1), ‖if e ≤ j then
      ∑ p, star (f p) * ∑ q, tubeEntry j V p q * g q else 0‖ ≤
        K * tubeB V * ρ ^ e * (tubeSob (5 / 8) f * tubeSob (5 / 8) g) *
          ((1 + (j : ℝ)) ^ 1 * ρ ^ j) := by
    intro j hj
    split_ifs with hej
    · refine (form_entry_form V f g (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans ?_
      rw [← hK, hρ2, mul_pow]
      have h1 : ρ ^ j ≤ ρ ^ e := pow_le_pow_of_le_one hρ0.le hρ1.le hej
      calc _ ≤ K * tubeB V * ((1 + j) * (ρ ^ e * ρ ^ j)) *
            (tubeSob (5 / 8) f * tubeSob (5 / 8) g) := by gcongr
        _ = _ := by ring
    · rw [norm_zero]; positivity
  rw [hform, he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  calc _ ≤ K * tubeB V * ρ ^ e * (tubeSob (5 / 8) f * tubeSob (5 / 8) g) * S := by
        gcongr
        exact hsum _
    _ = _ := by ring

end AndersonEdge
