module

public import AndersonEdge.Restart.Scale

/-!
# The inverse of the physical pencil in the first Sobolev norm

§22.1 [sub:restart-1], after (22.3) [eq:G29]: the inverse bound from `H^{−1}` to `H¹`, the first
Sobolev norm of a counting column and the counting entries, at height `Hh²`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow
open AndersonEdge.Annular

noncomputable section

namespace AndersonEdge

/-- `Re⟨f, (4 − A)f⟩` is the sum of the squared bond differences, the energy in `‖f‖₁²` of
§22.1 [sub:restart-1]. -/
private lemma inverse_form_energy {l : ℕ} [NeZero l] (f : Site l → ℂ) :
    (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) *ᵥ f)).re =
      gridEnergy f := by
  have hmul : ∀ x : Site l, (Anderson2D.hopping l *ᵥ f) x =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := fun x => by
    simp [Anderson2D.hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  set c : Site l → Site l → ℝ := fun e x => (star (f x) * f (x + e)).re with hc
  have hshift : ∀ e : Site l, ∑ x, ‖f (x + e)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun e =>
    Equiv.sum_comp (Equiv.addRight e) (fun x => ‖f x‖ ^ 2)
  have hback : ∀ e : Site l, ∑ x, (star (f x) * f (x - e)).re = ∑ x, c e x := fun e => by
    rw [← Equiv.sum_comp (Equiv.addRight e) (fun x => (star (f x) * f (x - e)).re)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, hc, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsq : ∀ e x : Site l, ‖f (x + e) - f x‖ ^ 2 =
      ‖f (x + e)‖ ^ 2 + ‖f x‖ ^ 2 - 2 * c e x := fun e x => by
    simp only [hc, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hE : gridEnergy f = 4 * (∑ x, ‖f x‖ ^ 2) -
      (2 * (∑ x, c (1, 0) x) + 2 * (∑ x, c (0, 1) x)) := by
    simp only [gridEnergy, hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hshift]
    ring
  have hA : ∑ x, (star (f x) * (Anderson2D.hopping l *ᵥ f) x).re =
      2 * (∑ x, c (1, 0) x) + 2 * (∑ x, c (0, 1) x) := by
    simp only [hmul, mul_add, Complex.add_re, Finset.sum_add_distrib, hback]
    simp only [hc]
    ring
  have h4 : ∑ x, (star (f x) * ((4 : ℂ) * f x)).re = 4 * ∑ x, ‖f x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hE, ← hA, ← h4, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum]

/-- The imaginary part and the real part of `⟨g, Pg⟩`, `P = A + diag(Z) − E − diag(ζ)`, tested
after (22.3) [eq:G29]. -/
private lemma inverse_pairing {l : ℕ} [NeZero l] (E : ℝ) (Z : Site l → ℝ) (ζ : Site l → ℂ)
    (g : Site l → ℂ) :
    (star g ⬝ᵥ (fieldPencil (respHam Z) E 1 ζ *ᵥ g)).im = -∑ x, (ζ x).im * ‖g x‖ ^ 2 ∧
      (star g ⬝ᵥ (fieldPencil (respHam Z) E 1 ζ *ᵥ g)).re =
        -gridEnergy g + (∑ x, Z x * ‖g x‖ ^ 2) + (4 - E) * (∑ x, ‖g x‖ ^ 2) -
          ∑ x, (ζ x).re * ‖g x‖ ^ 2 := by
  set L : Matrix (Site l) (Site l) ℂ :=
    (4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l with hL
  have hLh : L.IsHermitian := by
    refine IsHermitian.sub ?_ Anderson2D.hopping_isHermitian
    refine IsHermitian.ext fun x y => ?_
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [one_apply_ne hxy, one_apply_ne (Ne.symm hxy)]
  have hP : fieldPencil (respHam Z) E 1 ζ =
      -L + diagonal (fun x => (((Z x + (4 - E) : ℝ)) : ℂ) - ζ x) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [fieldPencil, respHam, hL, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, one_apply_eq, diagonal_apply_eq, smul_eq_mul, Complex.ofReal_one,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
      ring
    · simp only [fieldPencil, respHam, hL, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, one_apply_ne hxy, diagonal_apply_ne _ hxy, smul_eq_mul, mul_zero]
      ring
  have hterm : ∀ x : Site l, star g x * ((diagonal fun x =>
      (((Z x + (4 - E) : ℝ)) : ℂ) - ζ x) *ᵥ g) x =
      ((((Z x + (4 - E) : ℝ)) : ℂ) - ζ x) * ((‖g x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_pow]
  have hB : star g ⬝ᵥ (fieldPencil (respHam Z) E 1 ζ *ᵥ g) =
      -(star g ⬝ᵥ (L *ᵥ g)) +
        ∑ x, ((((Z x + (4 - E) : ℝ)) : ℂ) - ζ x) * ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hP, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => hterm x)
  have him : (star g ⬝ᵥ (L *ᵥ g)).im = 0 := hLh.im_star_dotProduct_mulVec_self g
  have hre : (star g ⬝ᵥ (L *ᵥ g)).re = gridEnergy g := inverse_form_energy g
  constructor
  · rw [hB, Complex.add_im, Complex.neg_im, him, neg_zero, zero_add, Complex.im_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.im_mul_ofReal, Complex.sub_im, Complex.ofReal_im, zero_sub, neg_mul]
  · rw [hB, Complex.add_re, Complex.neg_re, hre, Complex.re_sum, Finset.mul_sum, add_assoc,
      add_sub_assoc, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => ?_)
    rw [Complex.re_mul_ofReal, Complex.sub_re, Complex.ofReal_re]
    ring

/-- The inverse bound after (22.3) [eq:G29] at the height `Hh²`: if `|⟨f, Pg⟩| ≤ A‖f‖₁` for all
`f`, `P = A + diag(Z) − E − diag(ζ)`, then `‖g‖₁ ≤ C(1 + (1 + K + R)/H)A`. -/
theorem restart_inverse : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E K R H A : ℝ)
    (Z : Site l → ℝ) (ζ : Site l → ℂ), RestartScale l u h E → 0 ≤ K → 0 ≤ R → 0 < H →
    PotForm (K * h ^ 2) Z → (∀ x, |(ζ x).re| ≤ R * h ^ 2) → (∀ x, H * h ^ 2 ≤ (ζ x).im) →
    ∀ g : Site l → ℂ, (∀ f : Site l → ℂ,
        ‖star f ⬝ᵥ (fieldPencil (respHam Z) E 1 ζ *ᵥ g)‖ ≤ A * Real.sqrt (h1Sq h f)) →
      Real.sqrt (h1Sq h g) ≤ C * (1 + (1 + K + R) / H) * A := by
  refine ⟨7 / 3, by norm_num, fun l _ u h E K R H A Z ζ hs hK hR hH hZ hre him g hg => ?_⟩
  have hh : 0 < h := hs.mesh.1
  have hh2 : 0 < h ^ 2 := pow_pos hh 2
  have hnonneg : ∀ f : Site l → ℂ, 0 ≤ h1Sq h f := fun f => by
    unfold h1Sq gridEnergy
    positivity
  have hA : 0 ≤ A := by
    have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
    have h1 : 0 < h1Sq h (fun _ : Site l => (1 : ℂ)) := by
      have e : h1Sq h (fun _ : Site l => (1 : ℂ)) = h ^ 2 * ((l : ℝ) * l) := by
        simp [h1Sq, gridEnergy, ZMod.card]
      rw [e]
      positivity
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg fun _ => 1)) (Real.sqrt_pos.2 h1)
  obtain ⟨hIm, hRe⟩ := inverse_pairing E Z ζ g
  have hB := hg g
  set B := star g ⬝ᵥ (fieldPencil (respHam Z) E 1 ζ *ᵥ g) with hBdef
  set S := ∑ x, ‖g x‖ ^ 2 with hS
  set e := gridEnergy g with he
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => sq_nonneg _
  have he0 : 0 ≤ e := by
    rw [he]
    unfold gridEnergy
    positivity
  set n := Real.sqrt (h1Sq h g) with hn
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hn2 : n ^ 2 = h ^ 2 * S + e := by
    rw [hn, Real.sq_sqrt (hnonneg g), h1Sq]
  -- the imaginary part
  have him' : H * (h ^ 2 * S) ≤ A * n := by
    have h1 : H * h ^ 2 * S ≤ ∑ x, (ζ x).im * ‖g x‖ ^ 2 := by
      rw [hS, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (him x) (sq_nonneg _)
    have h2 : -B.im ≤ ‖B‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    rw [hIm, neg_neg] at h2
    rw [← mul_assoc]
    exact h1.trans (h2.trans hB)
  -- the real part
  have hre' : 3 / 4 * e - (1 + K + R) * (h ^ 2 * S) ≤ A * n := by
    have h1 : ∑ x, Z x * ‖g x‖ ^ 2 ≤ e / 4 + K * h ^ 2 * S := by
      have := (le_abs_self _).trans (hZ g)
      rwa [inverse_form_energy, ← he, ← hS] at this
    have h2 : (4 - E) * S ≤ h ^ 2 * S :=
      mul_le_mul_of_nonneg_right (by linarith [hs.energy.1]) hS0
    have h3 : -(R * h ^ 2 * S) ≤ ∑ x, (ζ x).re * ‖g x‖ ^ 2 := by
      rw [hS, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.1 (hre x)).1 (sq_nonneg _)
    have h4 : -B.re ≤ ‖B‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [hRe] at h4
    have h5 := h4.trans hB
    linear_combination h5 + h1 + h2 + h3
  set t := (1 + K + R) / H with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hH.le
  have hHt : 1 / H ≤ t := div_le_div_of_nonneg_right (by linarith) hH.le
  have hm : h ^ 2 * S ≤ 1 / H * (A * n) := by
    rw [one_div_mul_eq_div, le_div_iff₀' hH]
    exact him'
  have hKm : (1 + K + R) * (h ^ 2 * S) ≤ t * (A * n) := by
    refine (mul_le_mul_of_nonneg_left hm (by linarith)).trans_eq ?_
    rw [ht]
    ring
  have hAn : 0 ≤ A * n := mul_nonneg hA hn0
  have hsq : n ^ 2 ≤ 7 / 3 * (1 + t) * (A * n) := by
    have h1 := mul_le_mul_of_nonneg_right hHt hAn
    have h2 : 0 ≤ t * (A * n) := mul_nonneg ht0 hAn
    rw [hn2]
    linarith
  rcases hn0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hA
  · refine le_of_mul_le_mul_right ?_ h0
    rw [← sq]
    exact hsq.trans_eq (by ring)

/-- The pencil is invertible, the first Sobolev norms of its counting columns are at most
`C(1 + (1 + K + R)/H)√u`, and its entries at most `C(1 + (1 + K + R)/H)u`, after (22.3)
[eq:G29]. -/
theorem restart_columns : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E K R H : ℝ)
    (Z : Site l → ℝ) (ζ : Site l → ℂ), RestartScale l u h E → 0 ≤ K → 0 ≤ R → 0 < H →
    PotForm (K * h ^ 2) Z → (∀ x, |(ζ x).re| ≤ R * h ^ 2) → (∀ x, H * h ^ 2 ≤ (ζ x).im) →
    IsUnit (fieldPencil (respHam Z) E 1 ζ).det ∧ ∀ x z : Site l,
      Real.sqrt (h1Sq h fun y => unitG E ζ Z y z) ≤
          C * (1 + (1 + K + R) / H) * Real.sqrt u ∧
        ‖unitG E ζ Z x z‖ ≤ C * (1 + (1 + K + R) / H) * u := by
  obtain ⟨C₀, hC₀, hinv⟩ := restart_inverse
  obtain ⟨C₁, hC₁, hpt⟩ := restart_point_le
  set M := max (Real.sqrt C₁) C₁ with hM
  have hM0 : 0 < M := lt_of_lt_of_le hC₁ (le_max_right _ _)
  refine ⟨C₀ * M, mul_pos hC₀ hM0, fun l _ u h E K R H Z ζ hs hK hR hH hZ hre him => ?_⟩
  have hh : 0 < h := hs.mesh.1
  have hu0 : 0 ≤ u := by linarith [hs.size]
  have hherm : (respHam Z).IsHermitian :=
    Anderson2D.hopping_isHermitian.add
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))
  have hdet : IsUnit (fieldPencil (respHam Z) E 1 ζ).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hherm one_pos fun x =>
      lt_of_lt_of_le (mul_pos hH (pow_pos hh 2)) (him x))
  refine ⟨hdet, fun x z => ?_⟩
  set t := 1 + (1 + K + R) / H with ht
  have ht0 : 0 ≤ t := by
    have : 0 ≤ (1 + K + R) / H := div_nonneg (by linarith) hH.le
    linarith
  have hpoint : ∀ (f : Site l → ℂ) (y : Site l),
      ‖f y‖ ≤ Real.sqrt (C₁ * u) * Real.sqrt (h1Sq h f) := fun f y => by
    have h1 := (hpt l h hh hs.mesh.2 (by linarith [hs.side]) f y).2 u E hs
    rw [← Real.sqrt_mul (mul_nonneg hC₁.le hu0)]
    exact Real.le_sqrt_of_sq_le h1
  set g : Site l → ℂ := fun y => unitG E ζ Z y z with hg
  have hPg : fieldPencil (respHam Z) E 1 ζ *ᵥ g = Pi.single z 1 := by
    have e : g = (fieldPencil (respHam Z) E 1 ζ)⁻¹ *ᵥ Pi.single z 1 := by
      rw [mulVec_single_one]
      rfl
    rw [e, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hcol : Real.sqrt (h1Sq h g) ≤ C₀ * t * Real.sqrt (C₁ * u) := by
    refine hinv l u h E K R H _ Z ζ hs hK hR hH hZ hre him g fun f => ?_
    rw [hPg, dotProduct_single, mul_one, Pi.star_apply, norm_star]
    exact hpoint f z
  refine ⟨hcol.trans ?_, ?_⟩
  · rw [Real.sqrt_mul hC₁.le]
    calc C₀ * t * (Real.sqrt C₁ * Real.sqrt u)
        = C₀ * Real.sqrt C₁ * t * Real.sqrt u := by ring
      _ ≤ C₀ * M * t * Real.sqrt u := by
        gcongr
        exact le_max_left _ _
  · calc ‖unitG E ζ Z x z‖ ≤ Real.sqrt (C₁ * u) * Real.sqrt (h1Sq h g) := hpoint g x
      _ ≤ Real.sqrt (C₁ * u) * (C₀ * t * Real.sqrt (C₁ * u)) :=
        mul_le_mul_of_nonneg_left hcol (Real.sqrt_nonneg _)
      _ = C₀ * C₁ * t * u := by
        have e := Real.mul_self_sqrt (mul_nonneg hC₁.le hu0)
        linear_combination C₀ * t * e
      _ ≤ C₀ * M * t * u := by
        gcongr
        exact le_max_right _ _

/-- The kernel of a pencil with real symmetric hopping and a diagonal is symmetric. -/
theorem unitG_symm {l : ℕ} [NeZero l] (E : ℝ) (ζ : Site l → ℂ) (Z : Site l → ℝ) (x y : Site l) :
    unitG E ζ Z x y = unitG E ζ Z y x := by
  have hA : (Anderson2D.hopping l)ᵀ = Anderson2D.hopping l := by
    ext a b
    have h₁ : ∀ e : Site l, (a = b + e) ↔ (b = a - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site l, (a = b - e) ↔ (b = a + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [transpose_apply, Anderson2D.hopping, of_apply, h₁, h₂]
    ring
  have hP : (fieldPencil (respHam Z) E 1 ζ)ᵀ = fieldPencil (respHam Z) E 1 ζ := by
    simp only [fieldPencil, respHam, transpose_sub, transpose_add, transpose_smul, transpose_one,
      diagonal_transpose, hA]
  have hG : (unitG E ζ Z)ᵀ = unitG E ζ Z := by
    rw [unitG, transpose_nonsing_inv, hP]
  exact congrFun (congrFun hG y) x

end AndersonEdge
