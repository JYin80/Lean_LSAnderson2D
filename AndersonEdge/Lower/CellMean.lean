module

public import AndersonEdge.Packet.Space
public import AndersonEdge.Form.Grid
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A point value against the mean on a cell (§35.4)

(35.18) [eq:I19] on a rectangle of the torus. In units of sites the mesh `h` cancels, `δ/h` is the
side of the cell, and `‖∇_h v‖²` in `L²(μ)` is the sum of the squared differences over the bonds.
-/

@[expose] public section

open Matrix
open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge.Lower

variable {N : ℕ} [NeZero N]

/-- The mean of `f` over the rectangle with corner `a` and sides `m₁, m₂`. -/
def boxMean (a : Site N) (m₁ m₂ : ℕ) (f : Site N → ℂ) : ℂ :=
  ((m₁ : ℂ) * m₂)⁻¹ * ∑ x ∈ latBox a m₁ m₂, f x

/-- The gradient energy of a complex function over the bonds inside a set. -/
def boxEnergy (S : Finset (Site N)) (f : Site N → ℂ) : ℝ :=
  gradOn S (fun x => (f x).re) + gradOn S (fun x => (f x).im)

omit [NeZero N] in
/-- A rectangle with sides at most `N` has `m₁ m₂` sites. -/
private lemma cellMean_card (a : Site N) {m₁ m₂ : ℕ} (h₁N : m₁ ≤ N) (h₂N : m₂ ≤ N) :
    (latBox a m₁ m₂).card = m₁ * m₂ := by
  unfold latBox
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro p hp q hq h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
  simp only [Prod.mk.injEq, add_right_inj] at h
  obtain ⟨e1, e2⟩ := h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at e1 e2
  exact Prod.ext e1 e2

omit [NeZero N] in
/-- The square of the mean of a real function is at most the mean of its square. -/
private lemma cellMean_real (a : Site N) {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (h₁N : m₁ ≤ N)
    (h₂N : m₂ ≤ N) (f : Site N → ℝ) :
    ((((m₁ : ℝ) * m₂)⁻¹) * ∑ x ∈ latBox a m₁ m₂, f x) ^ 2 ≤
      ((m₁ : ℝ) * m₂)⁻¹ * ∑ x ∈ latBox a m₁ m₂, f x ^ 2 := by
  have hc := sq_sum_le_card_mul_sum_sq (s := latBox a m₁ m₂) (f := f)
  rw [cellMean_card a h₁N h₂N] at hc
  push_cast at hc
  have hm : 0 < (m₁ : ℝ) * m₂ := by positivity
  rw [mul_pow, sq ((m₁ : ℝ) * m₂)⁻¹, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rwa [inv_mul_le_iff₀ hm]

omit [NeZero N] in
/-- The real and imaginary parts of the mean are the means of the parts. -/
private lemma cellMean_parts (a : Site N) (m₁ m₂ : ℕ) (f : Site N → ℂ) :
    (boxMean a m₁ m₂ f).re = ((m₁ : ℝ) * m₂)⁻¹ * ∑ x ∈ latBox a m₁ m₂, (f x).re ∧
    (boxMean a m₁ m₂ f).im = ((m₁ : ℝ) * m₂)⁻¹ * ∑ x ∈ latBox a m₁ m₂, (f x).im := by
  unfold boxMean
  rw [show ((m₁ : ℂ) * m₂)⁻¹ = ((((m₁ : ℝ) * m₂)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
  exact ⟨rfl, rfl⟩

/-- The squared modulus is the sum of the squares of the two parts. -/
private lemma cellMean_norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

omit [NeZero N] in
/-- Subtracting a constant does not change the gradient energy. -/
private lemma cellMean_grad_sub (S : Finset (Site N)) (f : Site N → ℝ) (c : ℝ) :
    gradOn S (fun x => f x - c) = gradOn S f := by
  unfold gradOn
  simp only [sub_sub_sub_cancel_right]

/-- (35.18) [eq:I19]: `|v(p) − v̄_J|² ≤ C(1 + log(δ/h))‖∇_h v‖²_{2,μ;J}` for every site `p` of a
rectangle `J` with sides of ratio at most `8`; `m₁` is the number of sites of one side. -/
theorem point_sub_boxMean : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (a : Site N) (m₁ m₂ : ℕ),
    1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ N → m₂ ≤ N → m₁ ≤ 8 * m₂ → m₂ ≤ 8 * m₁ →
    ∀ (f : Site N → ℂ), ∀ p ∈ latBox a m₁ m₂,
      ‖f p - boxMean a m₁ m₂ f‖ ^ 2 ≤ C * (1 + Real.log m₁) * boxEnergy (latBox a m₁ m₂) f := by
  obtain ⟨C, hC, H⟩ := box_pinned_poincare
  refine ⟨C, hC, fun N _ a m₁ m₂ h₁ h₂ h₁N h₂N h12 h21 f p hp => ?_⟩
  have hm : 0 < (m₁ : ℝ) * m₂ := by positivity
  have key : ∀ g : Site N → ℝ,
      (g p - ((m₁ : ℝ) * m₂)⁻¹ * ∑ x ∈ latBox a m₁ m₂, g x) ^ 2 ≤
        C * (1 + Real.log m₁) * gradOn (latBox a m₁ m₂) g := by
    intro g
    have h0 := H N a m₁ m₂ h₁ h₂ h₁N h₂N h12 h21 (fun x => g x - g p) ⟨p, hp, sub_self _⟩
    rw [cellMean_grad_sub] at h0
    have h1 := cellMean_real a h₁ h₂ h₁N h₂N (fun x => g x - g p)
    rw [Finset.sum_sub_distrib, Finset.sum_const, cellMean_card a h₁N h₂N, nsmul_eq_mul,
      mul_sub] at h1
    push_cast at h1
    rw [← mul_assoc (((m₁ : ℝ) * m₂)⁻¹) _ (g p), inv_mul_cancel₀ hm.ne', one_mul] at h1
    calc _ = (((m₁ : ℝ) * m₂)⁻¹ * (∑ x ∈ latBox a m₁ m₂, g x) - g p) ^ 2 := by ring
      _ ≤ _ := h1
      _ ≤ ((m₁ : ℝ) * m₂)⁻¹ *
            (C * (m₁ * m₂) * (1 + Real.log m₁) * gradOn (latBox a m₁ m₂) g) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = _ := by field_simp
  obtain ⟨e1, e2⟩ := cellMean_parts a m₁ m₂ f
  rw [cellMean_norm_sq, Complex.sub_re, Complex.sub_im, e1, e2, boxEnergy, mul_add]
  exact add_le_add (key fun x => (f x).re) (key fun x => (f x).im)

/-- The mean against the second norm, used after (35.18) [eq:I19]. -/
theorem boxMean_sq_le (a : Site N) {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (h₁N : m₁ ≤ N)
    (h₂N : m₂ ≤ N) (f : Site N → ℂ) :
    ‖boxMean a m₁ m₂ f‖ ^ 2 ≤ ((m₁ : ℝ) * m₂)⁻¹ * ∑ x ∈ latBox a m₁ m₂, ‖f x‖ ^ 2 := by
  obtain ⟨e1, e2⟩ := cellMean_parts a m₁ m₂ f
  rw [cellMean_norm_sq, e1, e2]
  have a1 := cellMean_real a h₁ h₂ h₁N h₂N (fun x => (f x).re)
  have a2 := cellMean_real a h₁ h₂ h₁N h₂N (fun x => (f x).im)
  have e : ∑ x ∈ latBox a m₁ m₂, ‖f x‖ ^ 2 = (∑ x ∈ latBox a m₁ m₂, (f x).re ^ 2) +
      ∑ x ∈ latBox a m₁ m₂, (f x).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => cellMean_norm_sq _
  rw [e, mul_add]
  exact add_le_add a1 a2

/-- A sum over the torus is unchanged by a translation. -/
private lemma cellMean_sum_shift {M : Type*} [AddCommMonoid M] (e : Site N) (F : Site N → M) :
    ∑ x, F (x + e) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight e) F

/-- A sum against the hopping matrix, grouped by the bonds. -/
private lemma cellMean_hop_sum (g : Site N → Site N → ℂ) :
    ∑ x, ∑ y, Anderson2D.hopping N x y * g x y =
      ∑ x, ((g x (x + (1, 0)) + g (x + (1, 0)) x) + (g x (x + (0, 1)) + g (x + (0, 1)) x)) := by
  have h1 : ∀ e : Site N, ∑ x, g x (x - e) = ∑ x, g (x + e) x := fun e => by
    rw [← cellMean_sum_shift e fun x => g x (x - e)]
    simp only [add_sub_cancel_right]
  simp only [Anderson2D.hopping, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h1]
  ring

/-- A quadratic form written as a double sum. -/
private lemma cellMean_form_eq (M : Matrix (Site N) (Site N) ℂ) (f : Site N → ℂ) :
    star f ⬝ᵥ (M *ᵥ f) = ∑ x, ∑ y, M x y * (star (f x) * f y) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- The form of `4 − A` is real and equals the sum of the squared differences. -/
private lemma cellMean_hop_energy (f : Site N → ℂ) :
    star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) - Anderson2D.hopping N) *ᵥ f) =
      ((∑ x, (‖f x - f (x + (1, 0))‖ ^ 2 + ‖f x - f (x + (0, 1))‖ ^ 2) : ℝ) : ℂ) := by
  have hN : ∀ e : Site N, ∑ x, star (f (x + e)) * f (x + e) = ∑ x, star (f x) * f x :=
    fun e => cellMean_sum_shift e fun x => star (f x) * f x
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, cellMean_form_eq,
    cellMean_hop_sum]
  have hsq : ∀ a b : ℂ, ((‖a - b‖ ^ 2 : ℝ) : ℂ) =
      star a * a + star b * b - (star a * b + star b * a) := fun a b => by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', ← RCLike.star_def, star_sub]
    ring
  simp only [Complex.ofReal_sum, Complex.ofReal_add, hsq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hN, dotProduct, Pi.star_apply, smul_eq_mul]
  ring

/-- The form of `4 − A` is the energy over the bonds. -/
theorem hopForm_eq_energy (f : Site N → ℂ) :
    (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site N) (Site N) ℂ) -
      Anderson2D.hopping N) *ᵥ f)).re =
      gridEnergy f := by
  refine (congrArg Complex.re (cellMean_hop_energy f)).trans ?_
  rw [Complex.ofReal_re]
  unfold gridEnergy
  exact Finset.sum_congr rfl fun x _ => by rw [norm_sub_rev, norm_sub_rev (f x)]

/-- The energies of disjoint sets add up to at most the full energy. -/
theorem boxEnergy_sum_le {ι : Type*} (J : Finset ι) (S : ι → Finset (Site N))
    (hS : (J : Set ι).PairwiseDisjoint S) (f : Site N → ℂ) :
    ∑ j ∈ J, boxEnergy (S j) f ≤ gridEnergy f := by
  classical
  have h1 : ∀ j ∈ J, boxEnergy (S j) f ≤
      ∑ x ∈ S j, (‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2) := by
    intro j _
    unfold boxEnergy gradOn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [cellMean_norm_sq, cellMean_norm_sq]
    simp only [Complex.sub_re, Complex.sub_im]
    split_ifs <;> linarith [sq_nonneg ((f (x + (1, 0))).re - (f x).re),
      sq_nonneg ((f (x + (1, 0))).im - (f x).im), sq_nonneg ((f (x + (0, 1))).re - (f x).re),
      sq_nonneg ((f (x + (0, 1))).im - (f x).im)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_biUnion hS]
  exact Finset.sum_le_univ_sum_of_nonneg fun x => by positivity

end AndersonEdge.Lower
