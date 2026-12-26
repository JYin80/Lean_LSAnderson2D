module

public import AndersonEdge.Dense.Resolvent
public import AndersonEdge.Dense.Chord
public import Anderson2D.Return.TransferSquares

/-!
# Decay of the resolvent and localization of a row

The bound `|G_xy| ≤ 2 η⁻¹ e^{-η d(x,y)/16}` in the proof of Proposition 37 [up:dense], for the full
operator and after deleting bonds, the moments of a row, and the replacement of a row by the one of
the operator cut along the boundary of the square of radius `r` around it.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The operator `H` of (2.2) [eq:model] without the bonds between the square of radius `r` around
`c` and its complement, proof of Proposition 37 [up:dense]. -/
def cutHam (M : ℝ) (r : ℕ) (c : Site l) (ω : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  Matrix.of fun y z =>
    if torusDist y c ≤ r ↔ torusDist z c ≤ r then hamiltonian M ω y z else 0

/-- The energy of the row at `x` for the cut operator, restricted to the square of radius `r`
around `x`: the local replacement of `d_x` in the proof of Proposition 37 [up:dense]. -/
def cutRow (M E η : ℝ) (r : ℕ) (ω : Site l → ℝ) (x : Site l) : ℝ :=
  ∑ y, if torusDist y x ≤ r then ‖chord x - chord y‖ ^ 2 *
    ‖(1 + (2 * Complex.I * η) • (((E : ℂ) - Complex.I * η) •
      (1 : Matrix (Site l) (Site l) ℂ) - cutHam M r x ω)⁻¹) x y‖ ^ 2 else 0

/-! ### Bonds and distances -/

/-- The entries of the adjacency matrix are real and nonnegative. -/
private theorem decay_hop_real (a b : Site l) :
    0 ≤ (hopping l a b).re ∧ hopping l a b = ((hopping l a b).re : ℂ) := by
  refine ⟨?_, Complex.ext rfl ?_⟩
  · simp only [hopping, Matrix.of_apply, Complex.add_re, apply_ite Complex.re, Complex.one_re,
      Complex.zero_re]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> split_ifs <;> norm_num
  · simp [hopping, apply_ite Complex.im]

/-- A sum weighted by one row of the adjacency matrix is the sum over the four neighbours. -/
private theorem decay_hop_sum (g : Site l → ℝ) (a : Site l) :
    ∑ b, (hopping l a b).re * g b =
      g (a + (1, 0)) + g (a - (1, 0)) + g (a + (0, 1)) + g (a - (0, 1)) := by
  simp [hopping, add_mul, Finset.sum_add_distrib, apply_ite Complex.re, ite_mul]

/-- The adjacency matrix is symmetric. -/
private theorem decay_hop_symm (a b : Site l) : hopping l a b = hopping l b a := by
  have h1 : ∀ v : Site l, (b = a + v ↔ a = b - v) := fun v =>
    ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have h2 : ∀ v : Site l, (b = a - v ↔ a = b + v) := fun v =>
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp only [hopping, Matrix.of_apply, h1, h2]
  ring

/-- The max distance is symmetric. -/
private theorem decay_dist_comm (x y : Site l) : torusDist x y = torusDist y x :=
  Anderson2D.Return.transferSquares_torusDist_comm x y

omit [NeZero l] in
/-- A site is at distance zero from itself. -/
private theorem decay_dist_self (x : Site l) : torusDist x x = 0 := by
  simp [torusDist, cyclicDist]

/-- The distance to a site changes by at most one along a bond. -/
private theorem decay_dist_step {a b : Site l} (h : (hopping l a b).re ≠ 0) (c : Site l) :
    torusDist b c ≤ torusDist a c + 1 ∧ torusDist a c ≤ torusDist b c + 1 := by
  have h4 : b = a + (1, 0) ∨ b = a - (1, 0) ∨ b = a + (0, 1) ∨ b = a - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    exact h (by simp [hopping, c1, c2, c3, c4])
  have hl := Anderson2D.Native.combesThomas_dist_lip a c
  rcases h4 with rfl | rfl | rfl | rfl
  exacts [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]

/-! ### The resolvent and its decay -/

open Matrix in
/-- For a Hermitian `H` the matrix `E - iη - H` is invertible, with inverse of norm at most
`1 / η`. -/
private theorem decay_inverse {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) (E : ℝ) {η : ℝ}
    (hη : 0 < η) :
    IsUnit (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - H) ∧
      Anderson2D.Flow.OpNormLe
        (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - H)⁻¹ (1 / η) := by
  set P := ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - H with hP
  have low : ∀ v : Site l → ℂ,
      η ^ 2 * Anderson2D.Return.l2sq v ≤ Anderson2D.Return.l2sq (P *ᵥ v) := by
    intro v
    have h0 : 0 ≤ Anderson2D.Return.l2sq v := Anderson2D.Return.transferSquares_l2_nonneg v
    have h1 : 0 ≤ Anderson2D.Return.l2sq (P *ᵥ v) := Anderson2D.Return.transferSquares_l2_nonneg _
    have him : (star v ⬝ᵥ (P *ᵥ v)).im = -(η * Anderson2D.Return.l2sq v) := by
      have h2 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
      rw [hP, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, Anderson2D.Return.transferSquares_dot_self, Complex.sub_im, h2, sub_zero,
        smul_eq_mul, Complex.im_mul_ofReal]
      simp
    have h3 : η * Anderson2D.Return.l2sq v ≤
        Real.sqrt (Anderson2D.Return.l2sq v) * Real.sqrt (Anderson2D.Return.l2sq (P *ᵥ v)) := by
      refine le_trans ?_ (Anderson2D.Return.transferSquares_cs v (P *ᵥ v))
      refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
      rw [him, abs_neg, abs_of_nonneg (mul_nonneg hη.le h0)]
    rcases h0.eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]
      exact h1
    · have h5 : 0 < Real.sqrt (Anderson2D.Return.l2sq v) := Real.sqrt_pos.2 h4
      have h6 : η * Real.sqrt (Anderson2D.Return.l2sq v) ≤
          Real.sqrt (Anderson2D.Return.l2sq (P *ᵥ v)) := by
        refine le_of_mul_le_mul_left ?_ h5
        rwa [mul_left_comm, Real.mul_self_sqrt h0]
      have h7 := pow_le_pow_left₀ (mul_nonneg hη.le h5.le) h6 2
      rwa [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h1] at h7
  have hunit : IsUnit P := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun v w hvw => ?_
    have h1 := low (v - w)
    rw [Matrix.mulVec_sub, hvw, sub_self] at h1
    have h2 : Anderson2D.Return.l2sq (0 : Site l → ℂ) = 0 := by simp [Anderson2D.Return.l2sq]
    rw [h2] at h1
    have h3 : Anderson2D.Return.l2sq (v - w) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 (pow_pos hη 2))
        (Anderson2D.Return.transferSquares_l2_nonneg _)
    funext a
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖(v - w) b‖).1 h3 a
      (Finset.mem_univ a)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
  refine ⟨hunit, fun v => ?_⟩
  change Anderson2D.Return.l2sq (P⁻¹ *ᵥ v) ≤ (1 / η) ^ 2 * Anderson2D.Return.l2sq v
  have h1 := low (P⁻¹ *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit),
    Matrix.one_mulVec] at h1
  rw [div_pow, one_pow, one_div, inv_mul_eq_div, le_div_iff₀' (pow_pos hη 2)]
  exact h1

/-- The exponential decay in the proof of Proposition 37 [up:dense], for every Hermitian matrix
whose off-diagonal entries are dominated by those of the adjacency matrix. -/
theorem dense_decay {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hop : ∀ x y, x ≠ y → ‖H x y‖ ≤ (hopping l x y).re) {E η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    IsUnit (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - H) ∧
      ∀ x y, ‖(((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - H)⁻¹ x y‖ ≤
        2 / η * Real.exp (-(η * torusDist x y / 16)) := by
  obtain ⟨hunit, hnorm⟩ := decay_inverse hH E hη
  refine ⟨hunit, fun x y => ?_⟩
  set P := ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - H with hP
  set φ : Site l → ℝ := fun a => Real.exp (η * torusDist a x / 16) with hφ
  have hφ0 : ∀ a, 0 < φ a := fun a => Real.exp_pos _
  set Q := Matrix.diagonal (fun a => ((φ a : ℝ) : ℂ)⁻¹) * P *
    Matrix.diagonal (fun a => ((φ a : ℝ) : ℂ)) - P with hQ
  have hent : ∀ a b, ‖Q a b‖ ≤ η / 8 * (hopping l a b).re := by
    intro a b
    have hR : 0 ≤ η / 8 * (hopping l a b).re :=
      mul_nonneg (by positivity) (decay_hop_real a b).1
    have hQab : Q a b = ((φ b / φ a - 1 : ℝ) : ℂ) * P a b := by
      have : ((φ a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hφ0 a).ne'
      rw [hQ, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      push_cast
      field_simp
    rw [hQab, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_ne a b with rfl | hab
    · rw [div_self (hφ0 a).ne', sub_self, abs_zero, zero_mul]
      exact hR
    have hPab : ‖P a b‖ ≤ (hopping l a b).re := by
      rw [hP, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero, zero_sub,
        norm_neg]
      exact hop a b hab
    by_cases h0 : (hopping l a b).re = 0
    · rw [h0] at hPab
      rw [le_antisymm hPab (norm_nonneg _), mul_zero]
      exact hR
    have hstep := decay_dist_step h0 x
    have h1 : (torusDist b x : ℝ) ≤ torusDist a x + 1 := by exact_mod_cast hstep.1
    have h2 : (torusDist a x : ℝ) ≤ torusDist b x + 1 := by exact_mod_cast hstep.2
    set t : ℝ := η * torusDist b x / 16 - η * torusDist a x / 16 with ht
    have htb : |t| ≤ η / 16 := by
      have h3 : t = η / 16 * ((torusDist b x : ℝ) - torusDist a x) := by rw [ht]; ring
      have h4 : |(torusDist b x : ℝ) - torusDist a x| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      rw [h3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < η / 16)]
      exact mul_le_of_le_one_right (by positivity) h4
    have h5 : φ b / φ a = Real.exp t := by rw [ht, Real.exp_sub]
    have h6 : |Real.exp t - 1| ≤ η / 8 := by
      refine (Real.abs_exp_sub_one_le (htb.trans (by linarith))).trans ?_
      linarith
    rw [h5]
    exact mul_le_mul h6 hPab (norm_nonneg _) (by positivity)
  have hrow : ∀ a : Site l, ∑ b, η / 8 * (hopping l a b).re = η / 2 := by
    intro a
    have h := decay_hop_sum (fun _ => (1 : ℝ)) a
    simp only [mul_one] at h
    rw [← Finset.mul_sum, h]
    ring
  have hschur : Anderson2D.Flow.OpNormLe Q (η / 2) := by
    refine Anderson2D.Return.transferSquares_schur Q (η / 2) (by positivity) (fun a => ?_)
      fun b => ?_
    · exact (Finset.sum_le_sum fun b _ => hent a b).trans_eq (hrow a)
    · refine (Finset.sum_le_sum fun a _ => hent a b).trans_eq ?_
      rw [← hrow b]
      exact Finset.sum_congr rfl fun a _ => by rw [decay_hop_symm a b]
  have h := Anderson2D.Return.transferSquares_ct P ((Matrix.isUnit_iff_isUnit_det _).1 hunit) hη
    hnorm φ hφ0 hschur x y
  have h1 : φ x = 1 := by
    simp only [hφ, decay_dist_self, Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]
  have h2 : φ y = Real.exp (η * torusDist x y / 16) := by simp only [hφ, decay_dist_comm y x]
  rw [h1, h2, div_one] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h

/-! ### The operators of the model -/

/-- The operator `H` of (2.2) [eq:model] is Hermitian, with off-diagonal entries dominated by the
adjacency matrix. -/
private theorem decay_ham (M : ℝ) (ω : Site l → ℝ) :
    (hamiltonian M ω).IsHermitian ∧
      ∀ x y, x ≠ y → ‖hamiltonian M ω x y‖ ≤ (hopping l x y).re := by
  refine ⟨Anderson2D.hamiltonian_isHermitian M ω, fun x y hxy => ?_⟩
  rw [hamiltonian, Matrix.add_apply, Matrix.diagonal_apply_ne _ hxy, add_zero]
  conv_lhs => rw [(decay_hop_real x y).2]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (decay_hop_real x y).1]

/-- The cut operator is Hermitian, with off-diagonal entries dominated by the adjacency matrix. -/
private theorem decay_cut (M : ℝ) (r : ℕ) (c : Site l) (ω : Site l → ℝ) :
    (cutHam M r c ω).IsHermitian ∧
      ∀ x y, x ≠ y → ‖cutHam M r c ω x y‖ ≤ (hopping l x y).re := by
  refine ⟨Matrix.IsHermitian.ext fun x y => ?_, fun x y hxy => ?_⟩
  · have h := (decay_ham M ω).1.apply x y
    simp only [cutHam, Matrix.of_apply]
    by_cases hc : torusDist x c ≤ r ↔ torusDist y c ≤ r
    · rw [ite_eq_left hc, ite_eq_left hc.symm, h]
    · rw [ite_eq_right hc, ite_eq_right fun h' => hc h'.symm, star_zero]
  · simp only [cutHam, Matrix.of_apply]
    split_ifs
    · exact (decay_ham M ω).2 x y hxy
    · simpa using (decay_hop_real x y).1

/-! ### Counting sites and bonds -/

/-- The periodic distance is at most the modulus of every integer representative of the
difference. -/
private theorem decay_cyc_le (u v : ZMod l) (w : ℤ) (h : u - v = (w : ZMod l)) :
    cyclicDist u v ≤ w.natAbs := by
  have h1 : cyclicDist u v = (u - v).valMinAbs.natAbs :=
    Anderson2D.Native.combesThomas_cyc_eq u v
  rw [h1]
  exact ZMod.natAbs_min_of_le_div_two l _ w (by rw [ZMod.coe_valMinAbs, h])
    (ZMod.natAbs_valMinAbs_le _)

/-- At most `8 (s + 1)` sites are at distance `s + 1` from a given site. -/
private theorem decay_card_shell (x : Site l) (s : ℕ) :
    (Finset.univ.filter fun y => torusDist x y = s + 1).card ≤ 8 * (s + 1) := by
  set I : Finset ℤ := Finset.Icc (-(s + 1 : ℤ)) (s + 1) with hI
  set J : Finset ℤ := Finset.Icc (-(s : ℤ)) s with hJ
  have hsub : (Finset.univ.filter fun y => torusDist x y = s + 1) ⊆
      (I ×ˢ I \ J ×ˢ J).image fun p => x + ((p.1 : ZMod l), (p.2 : ZMod l)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    refine Finset.mem_image.2 ⟨((y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs), ?_, ?_⟩
    · have h1 : cyclicDist y.1 x.1 = (y.1 - x.1).valMinAbs.natAbs :=
        Anderson2D.Native.combesThomas_cyc_eq _ _
      have h2 : cyclicDist y.2 x.2 = (y.2 - x.2).valMinAbs.natAbs :=
        Anderson2D.Native.combesThomas_cyc_eq _ _
      have h3 : max (cyclicDist y.1 x.1) (cyclicDist y.2 x.2) = s + 1 :=
        (decay_dist_comm y x).trans hy.2
      rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_product]
      simp only [hI, hJ, Finset.mem_Icc]
      omega
    · simp only [ZMod.coe_valMinAbs]
      exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have hJI : J ×ˢ J ⊆ I ×ˢ I := by
    have : J ⊆ I := Finset.Icc_subset_Icc (by omega) (by omega)
    exact Finset.product_subset_product this this
  have cI : I.card = 2 * s + 3 := by
    rw [hI, Int.card_Icc]
    omega
  have cJ : J.card = 2 * s + 1 := by
    rw [hJ, Int.card_Icc]
    omega
  rw [Finset.card_sdiff_of_subset hJI, Finset.card_product, Finset.card_product, cI, cJ,
    Nat.sub_le_iff_le_add]
  exact le_of_eq (by ring)

/-- The square of radius `r` has at most `(2r+1)²` sites. -/
private theorem decay_card_ball (x : Site l) (r : ℕ) :
    (Finset.univ.filter fun y => torusDist y x ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  set I : Finset ℤ := Finset.Icc (-(r : ℤ)) r with hI
  have hsub : (Finset.univ.filter fun y => torusDist y x ≤ r) ⊆
      (I ×ˢ I).image fun p => x + ((p.1 : ZMod l), (p.2 : ZMod l)) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    refine Finset.mem_image.2 ⟨((y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs), ?_, ?_⟩
    · have h1 : cyclicDist y.1 x.1 = (y.1 - x.1).valMinAbs.natAbs :=
        Anderson2D.Native.combesThomas_cyc_eq _ _
      have h2 : cyclicDist y.2 x.2 = (y.2 - x.2).valMinAbs.natAbs :=
        Anderson2D.Native.combesThomas_cyc_eq _ _
      have h3 : max (cyclicDist y.1 x.1) (cyclicDist y.2 x.2) ≤ r := hy.2
      rw [Finset.mem_product]
      simp only [hI, Finset.mem_Icc]
      omega
    · simp only [ZMod.coe_valMinAbs]
      exact Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have cI : I.card = 2 * r + 1 := by
    rw [hI, Int.card_Icc]
    omega
  rw [Finset.card_product, cI, sq]

/-- A sum over the sites of a nonnegative function of the distance that vanishes at zero. -/
private theorem decay_sum_dist (x : Site l) (g : ℕ → ℝ) (hg0 : g 0 = 0) (hg : ∀ t, 0 ≤ g t) :
    ∑ y, g (torusDist x y) ≤ ∑ t ∈ Finset.range l, 8 * t * g t := by
  have hmap : ∀ y ∈ (Finset.univ : Finset (Site l)), torusDist x y ∈ Finset.range l := by
    intro y _
    refine Finset.mem_range.2 (max_lt ?_ ?_) <;>
      exact lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt _)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_congr rfl fun y hy => congrArg g (Finset.mem_filter.1 hy).2, Finset.sum_const,
    nsmul_eq_mul]
  rcases t with _ | s
  · simp [hg0]
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast decay_card_shell x s) (hg _)

/-- The series `∑ t^m e^{-ηt/n}` is at most `m! ((n+1)/η)^{m+1}` for `η ≤ 1 ≤ n`. -/
private theorem decay_series (m N : ℕ) {η n : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hn : 1 ≤ n) :
    ∑ t ∈ Finset.range N, (t : ℝ) ^ m * Real.exp (-(η * t / n)) ≤
      m.factorial * ((n + 1) / η) ^ (m + 1) := by
  have hn0 : 0 < n := by linarith
  set q := Real.exp (-(η / n)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hgap : η / (n + 1) ≤ 1 - q := by
    have h1 : q * (η / n + 1) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hq0.le).trans_eq ?_
      rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : q * (η + n) ≤ n := by
      have h := mul_le_mul_of_nonneg_right h1 hn0.le
      rwa [one_mul, mul_assoc, add_mul, div_mul_cancel₀ _ hn0.ne', one_mul] at h
    have h3 : q ≤ 1 := by
      rw [hq]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h4 : q * η ≤ η := mul_le_of_le_one_left hη.le h3
    have h5 : (1 - q) * η ≤ 1 - q := mul_le_of_le_one_right (by linarith) hη1
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hgap0 : 0 < η / (n + 1) := div_pos hη (by linarith)
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq0]
    linarith
  have hsum : Summable fun t : ℕ => ((t + m).choose m : ℝ) * q ^ t :=
    summable_choose_mul_geometric_of_norm_lt_one m hq1
  have hterm : ∀ t : ℕ, (t : ℝ) ^ m * Real.exp (-(η * t / n)) ≤
      m.factorial * (((t + m).choose m : ℝ) * q ^ t) := by
    intro t
    have h1 : Real.exp (-(η * t / n)) = q ^ t := by
      rw [hq, ← Real.exp_natCast_mul]
      congr 1
      ring
    have h2 : t ^ m ≤ m.factorial * (t + m).choose m := by
      rw [← Nat.ascFactorial_eq_factorial_mul_choose]
      exact (Nat.pow_le_pow_left (Nat.le_succ t) m).trans (Nat.pow_succ_le_ascFactorial _ _)
    have h3 : (t : ℝ) ^ m ≤ m.factorial * ((t + m).choose m : ℝ) := by exact_mod_cast h2
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (pow_nonneg hq0.le _)
  calc ∑ t ∈ Finset.range N, (t : ℝ) ^ m * Real.exp (-(η * t / n))
      ≤ ∑ t ∈ Finset.range N, m.factorial * (((t + m).choose m : ℝ) * q ^ t) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = m.factorial * ∑ t ∈ Finset.range N, ((t + m).choose m : ℝ) * q ^ t := by
        rw [Finset.mul_sum]
    _ ≤ m.factorial * ∑' t : ℕ, ((t + m).choose m : ℝ) * q ^ t :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun t _ => by positivity) (by positivity)
    _ = m.factorial * (1 / (1 - q) ^ (m + 1)) := by
        rw [tsum_choose_mul_geometric_of_norm_lt_one m hq1]
    _ ≤ m.factorial * ((n + 1) / η) ^ (m + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show ((n + 1) / η) ^ (m + 1) = 1 / (η / (n + 1)) ^ (m + 1) by
          rw [← one_div_pow, one_div_div]]
        exact one_div_le_one_div_of_le (pow_pos hgap0 _) (pow_le_pow_left₀ hgap0.le hgap _)

/-! ### The moments of a row -/

/-- The squared chord distance is at most `8 d²`. -/
private theorem decay_chord_sq (x y : Site l) :
    ‖chord x - chord y‖ ^ 2 ≤ 8 * (torusDist x y : ℝ) ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (chord_dist_le x y) 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  ring

/-- Off the diagonal `|S_xy|² ≤ 16 e^{-η d(x,y)/8}`. -/
private theorem decay_scatter {K : Matrix (Site l) (Site l) ℂ} (hK : K.IsHermitian)
    (hop : ∀ a b, a ≠ b → ‖K a b‖ ≤ (hopping l a b).re) {E η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {x y : Site l} (hxy : x ≠ y) :
    ‖(1 + (2 * Complex.I * η) • (((E : ℂ) - Complex.I * η) •
        (1 : Matrix (Site l) (Site l) ℂ) - K)⁻¹) x y‖ ^ 2 ≤
      16 * Real.exp (-(η * torusDist x y / 8)) := by
  have h := (dense_decay hK hop (E := E) hη hη1).2 x y
  rw [Matrix.add_apply, Matrix.one_apply_ne hxy, zero_add, Matrix.smul_apply, smul_eq_mul,
    norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hη, mul_one]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * η)) 2).trans_eq ?_
  have h1 : Real.exp (-(η * torusDist x y / 8)) =
      Real.exp (-(η * torusDist x y / 16)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h1]
  field_simp
  ring

/-- The moment of order `2j` of a row of `S`, for every Hermitian matrix dominated by the adjacency
matrix. -/
private theorem decay_moment {K : Matrix (Site l) (Site l) ℂ} (hK : K.IsHermitian)
    (hop : ∀ a b, a ≠ b → ‖K a b‖ ≤ (hopping l a b).re) {E η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (x : Site l) {j : ℕ} (hj : j ≠ 0) :
    ∑ y, ‖chord x - chord y‖ ^ (2 * j) *
        ‖(1 + (2 * Complex.I * η) • (((E : ℂ) - Complex.I * η) •
          (1 : Matrix (Site l) (Site l) ℂ) - K)⁻¹) x y‖ ^ 2 ≤
      128 * 8 ^ j * (2 * j + 1).factorial * (9 / η) ^ (2 * j + 2) := by
  set g : ℕ → ℝ := fun t => 16 * 8 ^ j * (t : ℝ) ^ (2 * j) * Real.exp (-(η * t / 8)) with hg
  have hterm : ∀ y, ‖chord x - chord y‖ ^ (2 * j) *
      ‖(1 + (2 * Complex.I * η) • (((E : ℂ) - Complex.I * η) •
        (1 : Matrix (Site l) (Site l) ℂ) - K)⁻¹) x y‖ ^ 2 ≤ g (torusDist x y) := by
    intro y
    rcases eq_or_ne x y with rfl | hxy
    · rw [sub_self, norm_zero, zero_pow (mul_ne_zero two_ne_zero hj), zero_mul]
      positivity
    have h1 : ‖chord x - chord y‖ ^ (2 * j) ≤ 8 ^ j * (torusDist x y : ℝ) ^ (2 * j) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) (decay_chord_sq x y) j
    refine (mul_le_mul h1 (decay_scatter hK hop hη hη1 hxy) (sq_nonneg _)
      (by positivity)).trans_eq ?_
    simp only [hg]
    ring
  have hg0 : g 0 = 0 := by
    simp only [hg, Nat.cast_zero, zero_pow (mul_ne_zero two_ne_zero hj), mul_zero, zero_mul]
  refine (Finset.sum_le_sum fun y _ => hterm y).trans
    ((decay_sum_dist x g hg0 fun t => by positivity).trans ?_)
  have h1 : ∑ t ∈ Finset.range l, 8 * (t : ℝ) * g t =
      128 * 8 ^ j * ∑ t ∈ Finset.range l, (t : ℝ) ^ (2 * j + 1) * Real.exp (-(η * t / 8)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hg, pow_succ]
    ring
  have h2 := decay_series (2 * j + 1) l (n := 8) hη hη1 (by norm_num)
  rw [show (8 : ℝ) + 1 = 9 by norm_num] at h2
  rw [h1]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  ring

/-- The moments of a row in Proposition 37 [up:dense]: `C η⁻⁶` for the fourth moment and `C η⁻⁴` for
the second, for every sample, side and energy. -/
theorem rowMoment_le : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (M E η : ℝ), 0 < η → η ≤ 1 →
    ∀ (ω : Site l → ℝ) (x : Site l), rowMoment 4 M E η ω x ≤ C * η ^ (-6 : ℤ) ∧
      rowMoment 2 M E η ω x ≤ C * η ^ (-4 : ℤ) := by
  refine ⟨8192 * 120 * 9 ^ 6, by positivity, fun l _ M E η hη hη1 ω x => ⟨?_, ?_⟩⟩
  · refine (decay_moment (decay_ham M ω).1 (decay_ham M ω).2 hη hη1 x (j := 2)
      two_ne_zero).trans_eq ?_
    rw [zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast,
      show Nat.factorial (2 * 2 + 1) = 120 from rfl]
    push_cast
    ring
  · refine (decay_moment (decay_ham M ω).1 (decay_ham M ω).2 hη hη1 x (j := 1)
      one_ne_zero).trans ?_
    have h : 128 * 8 ^ 1 * ((2 * 1 + 1).factorial : ℝ) * (9 / η) ^ (2 * 1 + 2) =
        1024 * 6 * 9 ^ 4 * (η ^ 4)⁻¹ := by
      rw [show Nat.factorial (2 * 1 + 1) = 6 from rfl]
      push_cast
      ring
    rw [h, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ### The cut operator -/

/-- The indicator of the square of radius `r` commutes with a matrix without entries across its
boundary, and with the inverse of that matrix. -/
private theorem decay_block (r : ℕ) (x : Site l) {P : Matrix (Site l) (Site l) ℂ}
    (hP : IsUnit P.det) (h : ∀ a b, ¬(torusDist a x ≤ r ↔ torusDist b x ≤ r) → P a b = 0) :
    Matrix.diagonal (fun a => if torusDist a x ≤ r then (1 : ℂ) else 0) * P =
        P * Matrix.diagonal (fun a => if torusDist a x ≤ r then (1 : ℂ) else 0) ∧
      Matrix.diagonal (fun a => if torusDist a x ≤ r then (1 : ℂ) else 0) * P⁻¹ =
        P⁻¹ * Matrix.diagonal (fun a => if torusDist a x ≤ r then (1 : ℂ) else 0) := by
  set D := Matrix.diagonal (fun a => if torusDist a x ≤ r then (1 : ℂ) else 0) with hD
  have h1 : D * P = P * D := by
    ext a b
    rw [hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hab : torusDist a x ≤ r ↔ torusDist b x ≤ r
    · rw [mul_comm]
      congr 1
      exact if_congr hab rfl rfl
    · rw [h a b hab, mul_zero, zero_mul]
  refine ⟨h1, ?_⟩
  symm
  calc P⁻¹ * D = P⁻¹ * D * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    _ = P⁻¹ * (D * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = D * P⁻¹ := by
        rw [h1, ← Matrix.mul_assoc P⁻¹, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]

/-- The matrix `E - iη - H^x` of the cut operator has no entries across the boundary. -/
private theorem decay_cut_zero (M : ℝ) (z : ℂ) (r : ℕ) (x : Site l) (ω : Site l → ℝ) (a b : Site l)
    (hab : ¬(torusDist a x ≤ r ↔ torusDist b x ≤ r)) :
    (z • (1 : Matrix (Site l) (Site l) ℂ) - cutHam M r x ω) a b = 0 := by
  have hne : a ≠ b := fun e => hab (by rw [e])
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, cutHam,
    Matrix.of_apply, ite_eq_right hab, sub_zero]

/-- The row at `x` of the resolvent of the cut operator depends only on the sample in the square of
radius `r` around `x`. -/
private theorem decay_cut_local (M E : ℝ) {η : ℝ} (hη : 0 < η) (r : ℕ) (x : Site l)
    (ω ω' : Site l → ℝ) (h : ∀ z, torusDist z x ≤ r → ω z = ω' z) (y : Site l) :
    (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - cutHam M r x ω)⁻¹ x y =
      (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) -
        cutHam M r x ω')⁻¹ x y := by
  set P := ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - cutHam M r x ω with hP
  set P' := ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - cutHam M r x ω'
    with hP'
  have u : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (decay_inverse (decay_cut M r x ω).1 E hη).1
  have u' : IsUnit P'.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (decay_inverse (decay_cut M r x ω').1 E hη).1
  have b := decay_block r x u (decay_cut_zero M _ r x ω)
  have b' := decay_block r x u' (decay_cut_zero M _ r x ω')
  set D := Matrix.diagonal (fun a => if torusDist a x ≤ r then (1 : ℂ) else 0) with hD
  have hDP : D * P = D * P' := by
    ext a c
    rw [hD, Matrix.diagonal_mul, Matrix.diagonal_mul]
    split_ifs with ha
    · have hc : cutHam M r x ω a c = cutHam M r x ω' a c := by
        simp only [cutHam, Matrix.of_apply, hamiltonian, Matrix.add_apply, Matrix.diagonal_apply,
          h a ha]
      rw [hP, hP', Matrix.sub_apply, Matrix.sub_apply, hc]
    · rw [zero_mul, zero_mul]
  have key : D * P⁻¹ = D * P'⁻¹ := by
    calc D * P⁻¹ = D * P⁻¹ * (P' * P'⁻¹) := by rw [Matrix.mul_nonsing_inv _ u', Matrix.mul_one]
      _ = P⁻¹ * (D * P') * P'⁻¹ := by rw [b.2]; simp only [Matrix.mul_assoc]
      _ = D * P'⁻¹ := by
          rw [← hDP, b.1, ← Matrix.mul_assoc P⁻¹, Matrix.nonsing_inv_mul _ u, Matrix.one_mul]
  have hx : torusDist x x ≤ r := by rw [decay_dist_self]; exact Nat.zero_le _
  have hk := congrFun (congrFun key x) y
  rwa [hD, Matrix.diagonal_mul, Matrix.diagonal_mul, ite_eq_left hx, one_mul, one_mul] at hk

/-- The localized energy depends only on the variables in the square of radius `r`, and is a
measurable function of the sample; proof of Proposition 37 [up:dense]. -/
theorem cutRow_local (M E : ℝ) {η : ℝ} (hη : 0 < η) (r : ℕ) (x : Site l) :
    (∀ ω ω' : Site l → ℝ, (∀ z, torusDist z x ≤ r → ω z = ω' z) →
      cutRow M E η r ω x = cutRow M E η r ω' x) ∧
    Measurable fun ω => cutRow M E η r ω x := by
  refine ⟨fun ω ω' h => ?_, ?_⟩
  · refine Finset.sum_congr rfl fun y _ => ?_
    have h1 := decay_cut_local M E hη r x ω ω' h y
    simp only [Matrix.add_apply, Matrix.smul_apply, h1]
  · have hP : Continuous fun ω : Site l → ℝ => ((E : ℂ) - Complex.I * η) •
        (1 : Matrix (Site l) (Site l) ℂ) - cutHam M r x ω := by
      refine continuous_matrix fun i j => ?_
      simp only [cutHam, hamiltonian, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Matrix.of_apply]
      split_ifs <;> fun_prop
    have hG : ∀ y, Measurable fun ω : Site l → ℝ => (((E : ℂ) - Complex.I * η) •
        (1 : Matrix (Site l) (Site l) ℂ) - cutHam M r x ω)⁻¹ x y := by
      intro y
      simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      exact hP.matrix_det.measurable.inv.mul (hP.matrix_adjugate.matrix_elem _ _).measurable
    refine Finset.measurable_sum _ fun y _ => ?_
    split_ifs
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (((hG y).const_mul _).const_add _).norm.pow_const 2 |>.const_mul _
    · exact measurable_const

/-- The localized energy is at most `C η⁻⁴`, proof of Proposition 37 [up:dense]. -/
theorem cutRow_le : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (M E η : ℝ) (r : ℕ), 0 < η → η ≤ 1 →
    ∀ (ω : Site l → ℝ) (x : Site l), 0 ≤ cutRow M E η r ω x ∧
      cutRow M E η r ω x ≤ C * η ^ (-4 : ℤ) := by
  refine ⟨1024 * 6 * 9 ^ 4, by positivity, fun l _ M E η r hη hη1 ω x => ⟨?_, ?_⟩⟩
  · refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · positivity
    · exact le_rfl
  · have h := decay_moment (decay_cut M r x ω).1 (decay_cut M r x ω).2 (E := E) hη hη1 x (j := 1)
      one_ne_zero
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (h.trans_eq ?_)
    · split_ifs
      · exact le_rfl
      · positivity
    · rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast,
        show Nat.factorial (2 * 1 + 1) = 6 from rfl]
      push_cast
      ring

/-! ### The error of the localization -/

/-- A coordinate in an interval of radius `r` whose neighbour is outside is an end point. -/
private theorem decay_edge (r : ℕ) (u c : ZMod l) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h : cyclicDist u c ≤ r) (h' : ¬cyclicDist (u + (σ : ZMod l)) c ≤ r) :
    u = c + ((σ * r : ℤ) : ZMod l) := by
  have h0 : cyclicDist u c = (u - c).valMinAbs.natAbs :=
    Anderson2D.Native.combesThomas_cyc_eq u c
  rw [h0] at h
  have hv : (u - c).valMinAbs = σ * r := by
    by_contra hne
    refine h' ?_
    have h1 : u + (σ : ZMod l) - c = (((u - c).valMinAbs + σ : ℤ) : ZMod l) := by
      rw [Int.cast_add, ZMod.coe_valMinAbs]
      ring
    refine (decay_cyc_le _ _ _ h1).trans ?_
    rcases hσ with rfl | rfl <;> omega
  rw [← hv, ZMod.coe_valMinAbs, add_sub_cancel]

omit [NeZero l] in
/-- A set of sites parametrized by the integers of modulus at most `r`. -/
private theorem decay_card_line (r : ℕ) (S : Finset (Site l)) (f : ℤ → Site l)
    (h : ∀ a ∈ S, ∃ k : ℤ, k.natAbs ≤ r ∧ a = f k) : S.card ≤ 2 * r + 1 := by
  have hsub : S ⊆ (Finset.Icc (-(r : ℤ)) r).image f := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := h a ha
    exact Finset.mem_image_of_mem f (Finset.mem_Icc.2 (by omega))
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

/-- At most `2r+1` sites of the square of radius `r` have a given neighbour outside it. -/
private theorem decay_face (r : ℕ) (x : Site l) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    (Finset.univ.filter fun a : Site l => torusDist a x ≤ r ∧
        ¬torusDist (a + ((σ : ZMod l), 0)) x ≤ r).card ≤ 2 * r + 1 ∧
      (Finset.univ.filter fun a : Site l => torusDist a x ≤ r ∧
        ¬torusDist (a + (0, (σ : ZMod l))) x ≤ r).card ≤ 2 * r + 1 := by
  have hc : ∀ u c : ZMod l, cyclicDist u c = (u - c).valMinAbs.natAbs := fun u c =>
    Anderson2D.Native.combesThomas_cyc_eq u c
  constructor
  · refine decay_card_line r _
      (fun k => (x.1 + ((σ * r : ℤ) : ZMod l), x.2 + (k : ZMod l))) fun a ha => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    obtain ⟨h3, h4⟩ := max_le_iff.1 h1
    have h5 : ¬cyclicDist (a.1 + (σ : ZMod l)) x.1 ≤ r := fun h =>
      h2 (max_le h (by simpa using h4))
    refine ⟨(a.2 - x.2).valMinAbs, hc _ _ ▸ h4, Prod.ext (decay_edge r _ _ hσ h3 h5) ?_⟩
    rw [ZMod.coe_valMinAbs, add_sub_cancel]
  · refine decay_card_line r _
      (fun k => (x.1 + (k : ZMod l), x.2 + ((σ * r : ℤ) : ZMod l))) fun a ha => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    obtain ⟨h3, h4⟩ := max_le_iff.1 h1
    have h5 : ¬cyclicDist (a.2 + (σ : ZMod l)) x.2 ≤ r := fun h =>
      h2 (max_le (by simpa using h3) h)
    refine ⟨(a.1 - x.1).valMinAbs, hc _ _ ▸ h3, Prod.ext ?_ (decay_edge r _ _ hσ h4 h5)⟩
    rw [ZMod.coe_valMinAbs, add_sub_cancel]

/-- The bonds that leave the square of radius `r`, counted with multiplicity, are at most
`4(2r+1)`. -/
private theorem decay_bonds (r : ℕ) (x : Site l) :
    ∑ a, ∑ b, (if torusDist a x ≤ r ∧ ¬torusDist b x ≤ r then (hopping l a b).re else 0) ≤
      4 * (2 * r + 1) := by
  have h1 : ∀ a : Site l,
      ∑ b, (if torusDist a x ≤ r ∧ ¬torusDist b x ≤ r then (hopping l a b).re else 0) =
        ∑ b, (hopping l a b).re *
          (if torusDist a x ≤ r ∧ ¬torusDist b x ≤ r then 1 else 0) := by
    intro a
    exact Finset.sum_congr rfl fun b _ => by rw [mul_ite, mul_one, mul_zero]
  have e : ∀ a v : Site l, a - v = a + -v := fun a v => sub_eq_add_neg a v
  have n1 : -((1, 0) : Site l) = ((((-1 : ℤ)) : ZMod l), 0) := by simp
  have n2 : -((0, 1) : Site l) = (0, (((-1 : ℤ)) : ZMod l)) := by simp
  have p1 : ((1, 0) : Site l) = ((((1 : ℤ)) : ZMod l), 0) := by simp
  have p2 : ((0, 1) : Site l) = (0, (((1 : ℤ)) : ZMod l)) := by simp
  simp only [h1, decay_hop_sum, Finset.sum_add_distrib, Finset.sum_boole]
  simp only [e, n1, n2]
  rw [p1, p2]
  have f1 := decay_face r x (σ := 1) (Or.inl rfl)
  have f2 := decay_face r x (σ := -1) (Or.inr rfl)
  refine le_trans (add_le_add (add_le_add (add_le_add (Nat.cast_le.2 f1.1) (Nat.cast_le.2 f2.1))
    (Nat.cast_le.2 f1.2)) (Nat.cast_le.2 f2.2)) (le_of_eq ?_)
  push_cast
  ring

/-- The resolvents of the full and of the cut operator differ in the row at `x` by at most
`16(2r+1) η⁻² e^{-ηr/16}`. -/
private theorem decay_diff (M E : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (r : ℕ)
    (ω : Site l → ℝ) (x y : Site l) :
    ‖(((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - hamiltonian M ω)⁻¹ x y -
        (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) -
          cutHam M r x ω)⁻¹ x y‖ ≤
      16 * (2 * r + 1) / η ^ 2 * Real.exp (-(η * r / 16)) := by
  have hH := dense_decay (decay_ham M ω).1 (decay_ham M ω).2 (E := E) hη hη1
  have hK := dense_decay (decay_cut M r x ω).1 (decay_cut M r x ω).2 (E := E) hη hη1
  set P := ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - hamiltonian M ω with hP
  set P' := ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - cutHam M r x ω
    with hP'
  have u : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hH.1
  have u' : IsUnit P'.det := (Matrix.isUnit_iff_isUnit_det _).1 hK.1
  have hres : P⁻¹ - P'⁻¹ = P'⁻¹ * (hamiltonian M ω - cutHam M r x ω) * P⁻¹ := by
    have h := Anderson2D.Return.transferSquares_resolvent P' P u' u
    have h' : P - P' = cutHam M r x ω - hamiltonian M ω := by
      rw [hP, hP', sub_sub_sub_cancel_left]
    rw [h'] at h
    rw [← neg_sub P'⁻¹ P⁻¹, h, ← neg_sub (hamiltonian M ω), Matrix.mul_neg, Matrix.neg_mul,
      neg_neg]
  have hzero : ∀ a, ¬torusDist a x ≤ r → P'⁻¹ x a = 0 := by
    intro a ha
    have hb := (decay_block r x u' (decay_cut_zero M _ r x ω)).2
    have hx : torusDist x x ≤ r := by rw [decay_dist_self]; exact Nat.zero_le _
    have h := congrFun (congrFun hb x) a
    rwa [Matrix.diagonal_mul, Matrix.mul_diagonal, ite_eq_left hx, ite_eq_right ha, one_mul,
      mul_zero] at h
  set c : ℝ := 4 / η ^ 2 * Real.exp (-(η * r / 16)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hterm : ∀ a b, ‖P'⁻¹ x a * (hamiltonian M ω - cutHam M r x ω) a b * P⁻¹ b y‖ ≤
      c * (if torusDist a x ≤ r ∧ ¬torusDist b x ≤ r then (hopping l a b).re else 0) := by
    intro a b
    have hR : 0 ≤ c * (if torusDist a x ≤ r ∧ ¬torusDist b x ≤ r
        then (hopping l a b).re else 0) := by
      refine mul_nonneg hc0 ?_
      split_ifs
      · exact (decay_hop_real a b).1
      · exact le_rfl
    by_cases ha : torusDist a x ≤ r
    swap
    · rw [hzero a ha, zero_mul, zero_mul, norm_zero]
      exact hR
    by_cases hb : torusDist b x ≤ r
    · have h0 : (hamiltonian M ω - cutHam M r x ω) a b = 0 := by
        rw [Matrix.sub_apply, cutHam, Matrix.of_apply, ite_eq_left (iff_of_true ha hb), sub_self]
      rw [h0, mul_zero, zero_mul, norm_zero]
      exact hR
    have hab : a ≠ b := fun e => hb (e ▸ ha)
    have hD : (hamiltonian M ω - cutHam M r x ω) a b = hamiltonian M ω a b := by
      rw [Matrix.sub_apply, cutHam, Matrix.of_apply, ite_eq_right fun h => hb (h.1 ha), sub_zero]
    have hDn : ‖(hamiltonian M ω - cutHam M r x ω) a b‖ ≤ (hopping l a b).re := by
      rw [hD]
      exact (decay_ham M ω).2 a b hab
    rw [ite_eq_left ⟨ha, hb⟩]
    by_cases h0 : (hopping l a b).re = 0
    · rw [h0] at hDn
      rw [norm_le_zero_iff.1 hDn, mul_zero, zero_mul, norm_zero, h0, mul_zero]
    have hfar : r ≤ torusDist x a := by
      have h := (decay_dist_step h0 x).1
      rw [decay_dist_comm]
      omega
    have hfar' : (r : ℝ) ≤ torusDist x a := by exact_mod_cast hfar
    have h1 : ‖P'⁻¹ x a‖ ≤ 2 / η * Real.exp (-(η * r / 16)) := by
      refine (hK.2 x a).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      have := mul_le_mul_of_nonneg_left hfar' hη.le
      linarith
    have h2 : ‖P⁻¹ b y‖ ≤ 2 / η := by
      refine (hH.2 b y).trans (mul_le_of_le_one_right (by positivity) ?_)
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    rw [norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul h1 hDn (norm_nonneg _) (by positivity)) h2 (norm_nonneg _)
      (mul_nonneg (by positivity) (decay_hop_real a b).1)).trans_eq ?_
    rw [hc]
    ring
  have hentry : P⁻¹ x y - P'⁻¹ x y =
      ∑ a, ∑ b, P'⁻¹ x a * (hamiltonian M ω - cutHam M r x ω) a b * P⁻¹ b y := by
    rw [← Matrix.sub_apply, hres, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [hentry]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hterm a b)).trans ?_)
  simp only [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (decay_bonds r x) hc0).trans_eq ?_
  rw [hc]
  ring

/-- The terms of the error inside the square. -/
private theorem decay_inside (M E : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (r : ℕ)
    (ω : Site l → ℝ) (x y : Site l) (hy : torusDist y x ≤ r) :
    |‖chord x - chord y‖ ^ 2 * ‖(1 + (2 * Complex.I * η) • (((E : ℂ) - Complex.I * η) •
          (1 : Matrix (Site l) (Site l) ℂ) - hamiltonian M ω)⁻¹) x y‖ ^ 2 -
        ‖chord x - chord y‖ ^ 2 * ‖(1 + (2 * Complex.I * η) • (((E : ℂ) - Complex.I * η) •
          (1 : Matrix (Site l) (Site l) ℂ) - cutHam M r x ω)⁻¹) x y‖ ^ 2| ≤
      2048 * r ^ 2 * (2 * r + 1) / η * Real.exp (-(η * r / 16)) := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_mul, zero_mul, sub_self, abs_zero]
    positivity
  have hH := (dense_decay (decay_ham M ω).1 (decay_ham M ω).2 (E := E) hη hη1).2 x y
  have hK := (dense_decay (decay_cut M r x ω).1 (decay_cut M r x ω).2 (E := E) hη hη1).2 x y
  have hd := decay_diff M E hη hη1 r ω x y
  set g := (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) -
    hamiltonian M ω)⁻¹ x y with hg
  set g' := (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) -
    cutHam M r x ω)⁻¹ x y with hg'
  have hS : ∀ A : Matrix (Site l) (Site l) ℂ,
      ‖(1 + (2 * Complex.I * η) • A) x y‖ = 2 * η * ‖A x y‖ := by
    intro A
    rw [Matrix.add_apply, Matrix.one_apply_ne hxy, zero_add, Matrix.smul_apply, smul_eq_mul,
      norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hη, mul_one]
  rw [hS, hS, ← hg, ← hg']
  have hle : ∀ t : ℝ, 0 ≤ t → t ≤ 2 / η * Real.exp (-(η * torusDist x y / 16)) → t ≤ 2 / η := by
    intro t _ ht
    refine ht.trans (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h1 : ‖g‖ ≤ 2 / η := hle _ (norm_nonneg _) hH
  have h2 : ‖g'‖ ≤ 2 / η := hle _ (norm_nonneg _) hK
  have h3 : |‖g‖ - ‖g'‖| ≤ 16 * (2 * r + 1) / η ^ 2 * Real.exp (-(η * r / 16)) :=
    (abs_norm_sub_norm_le _ _).trans hd
  have h4 : ‖chord x - chord y‖ ^ 2 ≤ 8 * (r : ℝ) ^ 2 := by
    refine (decay_chord_sq x y).trans ?_
    have : (torusDist x y : ℝ) ≤ r := by
      rw [decay_dist_comm]
      exact_mod_cast hy
    gcongr
  have h5 : ‖chord x - chord y‖ ^ 2 * (2 * η * ‖g‖) ^ 2 -
      ‖chord x - chord y‖ ^ 2 * (2 * η * ‖g'‖) ^ 2 =
      ‖chord x - chord y‖ ^ 2 * (4 * η ^ 2) * ((‖g‖ - ‖g'‖) * (‖g‖ + ‖g'‖)) := by ring
  have h6 : |‖g‖ + ‖g'‖| ≤ 4 / η := by
    rw [abs_of_nonneg (by positivity)]
    refine (add_le_add h1 h2).trans_eq ?_
    ring
  rw [h5, abs_mul, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ ‖chord x - chord y‖ ^ 2 * (4 * η ^ 2)), abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h4 (by positivity))
    (mul_le_mul h3 h6 (abs_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The terms of the error outside the square. -/
private theorem decay_outside {K : Matrix (Site l) (Site l) ℂ} (hK : K.IsHermitian)
    (hop : ∀ a b, a ≠ b → ‖K a b‖ ≤ (hopping l a b).re) {E η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (r : ℕ) {x y : Site l} (hy : ¬torusDist y x ≤ r) :
    ‖chord x - chord y‖ ^ 2 * ‖(1 + (2 * Complex.I * η) • (((E : ℂ) - Complex.I * η) •
        (1 : Matrix (Site l) (Site l) ℂ) - K)⁻¹) x y‖ ^ 2 ≤
      Real.exp (-(η * r / 16)) *
        (128 * (torusDist x y : ℝ) ^ 2 * Real.exp (-(η * torusDist x y / 16))) := by
  have hxy : x ≠ y := fun e => hy (by rw [← e, decay_dist_self]; exact Nat.zero_le _)
  have hfar : (r : ℝ) ≤ torusDist x y := by
    have : r ≤ torusDist x y := by
      rw [decay_dist_comm]
      omega
    exact_mod_cast this
  refine (mul_le_mul (decay_chord_sq x y) (decay_scatter hK hop hη hη1 hxy) (sq_nonneg _)
    (by positivity)).trans ?_
  have h1 : Real.exp (-(η * torusDist x y / 8)) =
      Real.exp (-(η * torusDist x y / 16)) * Real.exp (-(η * torusDist x y / 16)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-(η * torusDist x y / 16)) ≤ Real.exp (-(η * r / 16)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hfar hη.le
    linarith
  rw [h1]
  refine le_of_eq_of_le (b := Real.exp (-(η * torusDist x y / 16)) *
    (128 * (torusDist x y : ℝ) ^ 2 * Real.exp (-(η * torusDist x y / 16)))) (by ring) ?_
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The error of the localization is exponentially small in `η r`, for every sample; proof of
Proposition 37 [up:dense]. -/
theorem cutRow_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (M E η : ℝ) (r : ℕ), 0 < η → η ≤ 1 →
    1 ≤ r → ∀ (ω : Site l → ℝ) (x : Site l),
    |rowMoment 2 M E η ω x - cutRow M E η r ω x| ≤
      C * ((r : ℝ) ^ 5 * η⁻¹ + η ^ (-4 : ℤ)) * Real.exp (-(η * r / 16)) := by
  refine ⟨6144 * 17 ^ 4, by positivity, fun l _ M E η r hη hη1 hr ω x => ?_⟩
  set e : ℝ := Real.exp (-(η * r / 16)) with he
  have he0 : 0 < e := Real.exp_pos _
  set k : ℝ := 2048 * r ^ 2 * (2 * r + 1) / η * e with hk
  have hk0 : 0 ≤ k := by positivity
  set g : ℕ → ℝ := fun t => 128 * (t : ℝ) ^ 2 * Real.exp (-(η * t / 16)) with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => by positivity
  have hsplit : |rowMoment 2 M E η ω x - cutRow M E η r ω x| ≤
      ∑ y, ((if torusDist y x ≤ r then k else 0) + e * g (torusDist x y)) := by
    unfold rowMoment scatter cutRow
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    split_ifs with hy
    · exact (decay_inside M E hη hη1 r ω x y hy).trans
        (le_add_of_nonneg_right (mul_nonneg he0.le (hg0 _)))
    · rw [sub_zero, zero_add, abs_of_nonneg (by positivity)]
      exact decay_outside (decay_ham M ω).1 (decay_ham M ω).2 hη hη1 r hy
  have hin : ∑ y : Site l, (if torusDist y x ≤ r then k else 0) ≤ (2 * r + 1) ^ 2 * k := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast decay_card_ball x r) hk0
  have hout : ∑ y : Site l, g (torusDist x y) ≤ 6144 * 17 ^ 4 / η ^ 4 := by
    have h0 : g 0 = 0 := by simp [hg]
    refine (decay_sum_dist x g h0 hg0).trans ?_
    have h1 : ∑ t ∈ Finset.range l, 8 * (t : ℝ) * g t =
        1024 * ∑ t ∈ Finset.range l, (t : ℝ) ^ 3 * Real.exp (-(η * t / 16)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [hg]
      ring
    have h2 := decay_series 3 l (n := 16) hη hη1 (by norm_num)
    rw [show (16 : ℝ) + 1 = 17 by norm_num, show Nat.factorial 3 = 6 from rfl] at h2
    rw [h1]
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq ?_
    push_cast
    ring
  have h55 : (2 * (r : ℝ) + 1) ^ 2 * k ≤ 6144 * 17 ^ 4 * ((r : ℝ) ^ 5 * η⁻¹) * e := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 : (2 * (r : ℝ) + 1) ^ 3 ≤ (3 * r) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : (2 * (r : ℝ) + 1) ^ 2 * k =
        2048 * (r : ℝ) ^ 2 * (2 * r + 1) ^ 3 * (η⁻¹ * e) := by
      rw [hk]
      ring
    rw [h2]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity : (0 : ℝ) ≤ η⁻¹ * e)).trans ?_
    have h3 : 0 ≤ (r : ℝ) ^ 5 * (η⁻¹ * e) := by positivity
    calc 2048 * (r : ℝ) ^ 2 * (3 * r) ^ 3 * (η⁻¹ * e)
        = 55296 * ((r : ℝ) ^ 5 * (η⁻¹ * e)) := by ring
      _ ≤ 6144 * 17 ^ 4 * ((r : ℝ) ^ 5 * (η⁻¹ * e)) :=
          mul_le_mul_of_nonneg_right (by norm_num) h3
      _ = 6144 * 17 ^ 4 * ((r : ℝ) ^ 5 * η⁻¹) * e := by ring
  refine hsplit.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (add_le_add (hin.trans h55) (mul_le_mul_of_nonneg_left hout he0.le)).trans_eq ?_
  rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]
  ring

end AndersonEdge
