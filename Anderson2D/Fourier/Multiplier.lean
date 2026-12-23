module

public import Anderson2D.Fourier.Torus

/-!
# Fourier multipliers of the free kernel

The dispersion is even and changes sign under the half shift on an even side; the Haar cover
turns the symbol into `4 cos u cos v`; the transforms of `|r_{0x}|²` and `r_{0x}²` are grid
averages of products of symbols, and (5.5) holds for an even normalized symbol.
-/

@[expose] public section

open scoped Real
open Filter Topology

noncomputable section

namespace Anderson2D.Fourier

variable {L : ℕ} [NeZero L]

/-- The symbol is even on the grid. -/
theorem dispersion_neg (k : Site L) : dispersion L (-k) = dispersion L k := by
  have h : ∀ j : ZMod L, Real.cos (freq L (-j)) = Real.cos (freq L j) := by
    intro j
    by_cases hj : j = 0
    · rw [hj, neg_zero]
    · have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
      have hf : freq L (-j) = 2 * π - freq L j := by
        simp only [freq, ZMod.neg_val, ite_eq_right hj]
        rw [Nat.cast_sub (ZMod.val_lt j).le]
        field_simp
      rw [hf, Real.cos_two_pi_sub]
  simp only [dispersion, symbol, Prod.fst_neg, Prod.snd_neg, h]

/-- The product of two characters at one site adds the frequencies. -/
private lemma phase_mul_phase (k k' x : Site L) :
    phase L k x * phase L k' x = phase L (k + k') x := by
  simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
  ring

/-- The sum over the frequencies of the kernel can be taken with the character at `x`
in place of the character at `-x`, for an even summand. -/
private lemma sum_phase_sub_eq (g : Site L → ℂ) (hg : ∀ k, g (-k) = g k) (x : Site L) :
    ∑ k : Site L, phase L k (0 - x) * g k = ∑ k : Site L, phase L k x * g k := by
  refine Fintype.sum_equiv (Equiv.neg (Site L)) _ _ fun k => ?_
  have h : phase L k (0 - x) = phase L (-k) x := by
    simp only [phase, zero_sub, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]
  rw [Equiv.neg_apply, hg, h]

/-- The transform of a product of two character sums is the correlation of the coefficients. -/
private lemma sum_mul_sum_phase (f g : Site L → ℂ) (ξ : Site L) :
    ∑ x : Site L, (∑ k : Site L, phase L k x * f k) * (∑ k : Site L, phase L k x * g k) *
        phase L ξ x =
      (L : ℂ) ^ 2 * ∑ k : Site L, f k * g (-(k + ξ)) := by
  have hexp : ∀ x : Site L,
      (∑ k : Site L, phase L k x * f k) * (∑ k : Site L, phase L k x * g k) * phase L ξ x =
        ∑ k : Site L, ∑ k' : Site L, f k * g k' * phase L (k + k' + ξ) x := by
    intro x
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [← phase_mul_phase, ← phase_mul_phase]
    ring
  have hzero : ∀ k k' : Site L, k + k' + ξ = 0 ↔ k' = -(k + ξ) := by
    intro k k'
    rw [eq_neg_iff_add_eq_zero, add_comm k k', add_assoc]
  simp only [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, phase_sum, hzero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- The row of the kernel at the origin is the character sum of the symbol. -/
private lemma freeKernel_zero_row (z : ℂ) (x : Site L) :
    freeKernel L z 0 x =
      ((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, phase L k x * ((dispersion L k : ℂ) - z)⁻¹ := by
  simp only [freeKernel, Matrix.of_apply]
  rw [sum_phase_sub_eq _ (fun k => by rw [dispersion_neg])]

/-- The conjugate of the row of the kernel at the origin. -/
private lemma star_freeKernel_zero_row (z : ℂ) (x : Site L) :
    star (freeKernel L z 0 x) =
      ((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, phase L k x * star (((dispersion L k : ℂ) - z)⁻¹) := by
  have hc : star (((L : ℂ) ^ 2)⁻¹) = ((L : ℂ) ^ 2)⁻¹ := by
    simp only [star_inv₀, star_pow, star_natCast]
  have hp : ∀ k : Site L, star (phase L k x) = phase L k (0 - x) := by
    intro k
    simp only [phase, ← starRingEnd_apply, map_mul, zero_sub, Prod.fst_neg, Prod.snd_neg,
      mul_neg, AddChar.map_neg_eq_conj]
  rw [freeKernel_zero_row, star_mul', hc, star_sum]
  simp only [star_mul', hp]
  rw [sum_phase_sub_eq _ (fun k => by rw [dispersion_neg])]

/-- The normalization `V⁻² · V = V⁻¹` with `V = L²`. -/
private lemma sum_inv_sq_mul (L : ℕ) [NeZero L] (S : ℂ) :
    (((L : ℂ) ^ 2)⁻¹) ^ 2 * ((L : ℂ) ^ 2 * S) = ((L : ℂ) ^ 2)⁻¹ * S := by
  have hL : (L : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne L))
  field_simp

/-- The transform of `|r_{0x}|²` is `⟨r(p) \overline{r(p+ξ)}⟩_L`, the display before
(5.5). -/
theorem sum_freeKernel_normSq_phase (z : ℂ) (ξ : Site L) :
    ∑ x : Site L, ((‖freeKernel L z 0 x‖ ^ 2 : ℝ) : ℂ) * phase L ξ x =
      ((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L,
        ((dispersion L k : ℂ) - z)⁻¹ * star (((dispersion L (k + ξ) : ℂ) - z)⁻¹) := by
  have hx : ∀ x : Site L, ((‖freeKernel L z 0 x‖ ^ 2 : ℝ) : ℂ) * phase L ξ x =
      (((L : ℂ) ^ 2)⁻¹) ^ 2 *
        ((∑ k : Site L, phase L k x * ((dispersion L k : ℂ) - z)⁻¹) *
          (∑ k : Site L, phase L k x * star (((dispersion L k : ℂ) - z)⁻¹)) * phase L ξ x) := by
    intro x
    have h : ((‖freeKernel L z 0 x‖ ^ 2 : ℝ) : ℂ) =
        freeKernel L z 0 x * star (freeKernel L z 0 x) := by
      rw [Complex.ofReal_pow]
      exact (Complex.mul_conj' _).symm
    rw [h, star_freeKernel_zero_row, freeKernel_zero_row]
    ring
  simp only [hx]
  rw [← Finset.mul_sum, sum_mul_sum_phase, sum_inv_sq_mul]
  simp only [dispersion_neg]

/-- The transform of `r_{0x}²` is `⟨r(p) r(p+ξ)⟩_L`, the display before (5.5). -/
theorem sum_freeKernel_sq_phase (z : ℂ) (ξ : Site L) :
    ∑ x : Site L, freeKernel L z 0 x ^ 2 * phase L ξ x =
      ((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L,
        ((dispersion L k : ℂ) - z)⁻¹ * ((dispersion L (k + ξ) : ℂ) - z)⁻¹ := by
  have hx : ∀ x : Site L, freeKernel L z 0 x ^ 2 * phase L ξ x =
      (((L : ℂ) ^ 2)⁻¹) ^ 2 *
        ((∑ k : Site L, phase L k x * ((dispersion L k : ℂ) - z)⁻¹) *
          (∑ k : Site L, phase L k x * ((dispersion L k : ℂ) - z)⁻¹) * phase L ξ x) := by
    intro x
    rw [freeKernel_zero_row]
    ring
  simp only [hx]
  rw [← Finset.mul_sum, sum_mul_sum_phase, sum_inv_sq_mul]
  simp only [dispersion_neg]

/-- The identity (5.5) for an even symbol `r` with `γ⟨|r|²⟩_L = 1`:
`1 − γ⟨r(p) \overline{r(p+ξ)}⟩_L = (γ/2)⟨|r(p+ξ) − r(p)|²⟩_L`. -/
theorem one_sub_multiplier (r : Site L → ℂ) (hr : ∀ k, r (-k) = r k) (γ : ℝ)
    (hγ : (γ : ℂ) * (((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, ((‖r k‖ ^ 2 : ℝ) : ℂ)) = 1)
    (ξ : Site L) :
    1 - (γ : ℂ) * (((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, r k * star (r (k + ξ))) =
      (γ / 2 : ℂ) * (((L : ℂ) ^ 2)⁻¹ * ∑ k : Site L, ((‖r (k + ξ) - r k‖ ^ 2 : ℝ) : ℂ)) := by
  have hsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    intro w
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' w).symm
  have hshift : ∑ k : Site L, ((‖r (k + ξ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k : Site L, ((‖r k‖ ^ 2 : ℝ) : ℂ) :=
    Fintype.sum_equiv (Equiv.addRight ξ) _ _ fun k => by rw [Equiv.coe_addRight]
  have hsymm : ∑ k : Site L, r (k + ξ) * star (r k) =
      ∑ k : Site L, r k * star (r (k + ξ)) := by
    refine Fintype.sum_equiv ((Equiv.addRight ξ).trans (Equiv.neg (Site L))) _ _ fun k => ?_
    have h : -(k + ξ) + ξ = -k := by abel
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply, h, hr]
  have hdiff : ∑ k : Site L, ((‖r (k + ξ) - r k‖ ^ 2 : ℝ) : ℂ) =
      (2 * ∑ k : Site L, ((‖r k‖ ^ 2 : ℝ) : ℂ)) -
        (2 * ∑ k : Site L, r k * star (r (k + ξ))) := by
    have hk : ∀ k : Site L, ((‖r (k + ξ) - r k‖ ^ 2 : ℝ) : ℂ) =
        ((‖r (k + ξ)‖ ^ 2 : ℝ) : ℂ) + ((‖r k‖ ^ 2 : ℝ) : ℂ) -
          r (k + ξ) * star (r k) - r k * star (r (k + ξ)) := by
      intro k
      simp only [hsq, star_sub]
      ring
    simp only [hk, Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift, hsymm]
    ring
  rw [hdiff]
  linear_combination -hγ

end Anderson2D.Fourier
