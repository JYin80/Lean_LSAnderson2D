module

public import AndersonEdge.Pins.Basic
public import AndersonEdge.Readings.Guard

/-!
# The test at adjacent sites

The bound of the potential at single sites, and a lower bound of the entry for the endpoints of an
edge and of a path of two edges with strong damping at all other neighbours, §49.5
[sub:readings-5].
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge.Readings

open Pins

/-- The kinetic energy of a nonnegative function on the torus is at most four times the sum of its
squares, §49.5 [sub:readings-5]. -/
private lemma literal_grad_le {N : ℕ} [NeZero N] (f : Site N → ℝ) (hf : ∀ x, 0 ≤ f x) :
    Packet.latGrad f ≤ 4 * ∑ x, f x ^ 2 := by
  have hshift : ∀ e : Site N, ∑ x, f (x + e) ^ 2 = ∑ x, f x ^ 2 := fun e =>
    Equiv.sum_comp (Equiv.addRight e) fun x => f x ^ 2
  have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 := fun a b ha hb => by
    nlinarith [mul_nonneg ha hb]
  calc Packet.latGrad f
      ≤ ∑ x, ((f (x + (1, 0)) ^ 2 + f x ^ 2) + (f (x + (0, 1)) ^ 2 + f x ^ 2)) :=
        Finset.sum_le_sum fun x _ =>
          add_le_add (hsq _ _ (hf _) (hf _)) (hsq _ _ (hf _) (hf _))
    _ = 4 * ∑ x, f x ^ 2 := by
        simp only [Finset.sum_add_distrib, hshift]
        ring

/-- The form guard at the scale of the mesh bounds the potential at each site. This replaces the
maximum-coordinate guard of §49.5 [sub:readings-5]: with `m₀ = 1` the physical diagonal `4 + h² V`
is bounded. -/
theorem guard_site {N : ℕ} [NeZero N] {C m₀ h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {S : Set (Site N)} {V : Site N → ℝ} (hS : SmallForm C m₀ h S V) {x : Site N} (hx : x ∈ S) :
    h ^ 2 * |V x| ≤ 5 * C * m₀ * h := by
  set f : Site N → ℝ := fun y => if y = x then 1 else 0 with hf
  have hself : Anderson2D.torusDist x x = 0 := by
    simp [Anderson2D.torusDist, Anderson2D.cyclicDist]
  have hsupp : Packet.SuppIn {y | y ∈ S ∧ h * Anderson2D.torusDist y x ≤ h} f := by
    intro y hy
    refine ite_eq_right fun hyx => hy ?_
    rw [hyx]
    exact ⟨hx, by simpa [hself] using hh.le⟩
  have hd := hS h le_rfl hh1 x f hsupp
  have hsum : ∑ y, f y ^ 2 = 1 := by simp [hf]
  have hpair : (Packet.latPair h f fun y => V y * f y) = h ^ 2 * V x := by
    simp [Packet.latPair, hf]
  have hmass : Packet.latMass h f = h ^ 2 := by rw [Packet.latMass, hsum, mul_one]
  have hgrad : Packet.latGrad f ≤ 4 := by
    have := literal_grad_le f fun y => by
      simp only [hf]
      split_ifs <;> norm_num
    linarith
  have hgrad0 : 0 ≤ Packet.latGrad f :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hpair, hmass, div_self (pow_ne_zero 2 hh.ne'), abs_mul, abs_of_nonneg (sq_nonneg h)] at hd
  have h0 : 0 ≤ C * m₀ := by
    have h1 : 0 ≤ C * m₀ * (h * (Packet.latGrad f + 1)) := by
      rw [← mul_assoc]
      exact le_trans (mul_nonneg (sq_nonneg h) (abs_nonneg _)) hd
    exact nonneg_of_mul_nonneg_left h1 (mul_pos hh (by linarith))
  have h2 := mul_le_mul_of_nonneg_left (show Packet.latGrad f + 1 ≤ 5 by linarith)
    (mul_nonneg h0 hh.le)
  linarith

/-! ### Elimination of the damped neighbours -/

section elim

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℂ} {ε R : ℝ}

open scoped ComplexOrder in
/-- The dissipation of a matrix with a height and the additional damping `-i R` on the sites of `X`,
§49.5 [sub:readings-5]. -/
private lemma literal_dissip (hA : HasHeight ε A) (R : ℝ) (X : Finset V) (v : V → ℂ) :
    ε * (∑ x, ‖v x‖ ^ 2) + R * (∑ x ∈ X, ‖v x‖ ^ 2) ≤
      -(star v ⬝ᵥ
        ((A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0) *ᵥ v)).im := by
  have hadj : star v ⬝ᵥ (Aᴴ *ᵥ v) = star (star v ⬝ᵥ (A *ᵥ v)) := by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have hnorm : star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun x _ => Complex.conj_mul' (v x)
  have hdiag : star v ⬝ᵥ ((diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0) *ᵥ v) =
      ((R * ∑ x ∈ X, ‖v x‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.conj_mul' (v x), starRingEnd_apply]
    ring
  have h := (Complex.le_def.1 (hA.height.dotProduct_mulVec_nonneg v)).1
  rw [sub_mulVec, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_sub, hadj, hnorm] at h
  have him : ∀ z : ℂ, ((2 * Complex.I)⁻¹ • (star z - z)).re = -z.im := fun z => by
    have e : (2 * Complex.I)⁻¹ • (star z - z) = ((-z.im : ℝ) : ℂ) := by
      rw [smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by simp)]
      apply Complex.ext <;> simp [two_mul]
      ring
    rw [e, Complex.ofReal_re]
  rw [Complex.sub_re, him, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.zero_re] at h
  rw [sub_mulVec, dotProduct_sub, hdiag, Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im,
    mul_one]
  linarith

/-- The damped matrix is invertible, §49.5 [sub:readings-5]. -/
private lemma literal_unit (hA : HasHeight ε A) (hε : 0 < ε) (hR : 0 ≤ R) (X : Finset V) :
    IsUnit (A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0).det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨v, hv, hBv⟩ := exists_mulVec_eq_zero_iff.2 h0
  have h := literal_dissip hA R X v
  rw [hBv, dotProduct_zero, Complex.zero_im, neg_zero] at h
  have h1 : ∑ x, ‖v x‖ ^ 2 ≤ 0 := by
    have : 0 ≤ R * ∑ x ∈ X, ‖v x‖ ^ 2 :=
      mul_nonneg hR (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact nonpos_of_mul_nonpos_right (by linarith) hε
  refine hv (funext fun x => ?_)
  have h2 : ‖v x‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun y _ => sq_nonneg ‖v y‖) (Finset.mem_univ x)).trans h1
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg _)))

/-- The equations of the column `j` of the inverse at the sites of `P`, when every other neighbour
of `P` lies in `X`, at most eight sites with the additional damping `-i R`: the feedback of the
other sites is at most `8/R` times the sum of the moduli of the column on `P`, §49.5
[sub:readings-5]. -/
private lemma literal_reduce (hA : HasHeight ε A) (hε : 0 < ε) (hR : 0 < R) {X P : Finset V}
    (hXP : Disjoint X P) (hX : X.card ≤ 8) (hnear : ∀ p ∈ P, ∀ x ∈ X, ‖A p x‖ ≤ 1)
    (hfar : ∀ x ∉ X, x ∉ P → ∀ p ∈ P, A p x = 0) {j : V} (hj : j ∈ P) :
    ∀ p ∈ P, ‖(Pi.single j 1 : V → ℂ) p - ∑ q ∈ P, A p q *
        (A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0)⁻¹ q j‖ ≤
      8 / R * ∑ q ∈ P,
        ‖(A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0)⁻¹ q j‖ := by
  have hunit := literal_unit hA hε hR.le X
  have hdiss := literal_dissip hA R X
  set B := A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0 with hB
  set u : V → ℂ := B⁻¹ *ᵥ Pi.single j 1 with hu
  have huq : ∀ q, B⁻¹ q j = u q := fun q => by simp [hu]
  have hBu : B *ᵥ u = Pi.single j 1 := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  have hrow : ∀ p ∉ X, ∀ z, B p z = A p z := fun p hp z => by
    simp [hB, diagonal_apply, hp]
  have hoff : ∀ z p, z ≠ p → B z p = A p z := fun z p hzp => by
    rw [hB, Matrix.sub_apply, diagonal_apply_ne _ hzp, sub_zero]
    exact IsSymm.apply hA.symm p z
  set w : V → ℂ := fun z => if z ∈ P then 0 else u z with hw
  have hBw : ∀ z ∉ P, (B *ᵥ w) z = -∑ p ∈ P, B z p * u p := fun z hz => by
    have hsum : (B *ᵥ w) z + ∑ p ∈ P, B z p * u p = (B *ᵥ u) z := by
      simp only [mulVec, dotProduct]
      rw [show ∑ p ∈ P, B z p * u p = ∑ q, if q ∈ P then B z q * u q else 0 by
        rw [Finset.sum_ite_mem, Finset.univ_inter], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by by_cases hq : q ∈ P <;> simp [hw, hq]
    have hzj : z ≠ j := fun e => hz (e ▸ hj)
    rw [hBu, Pi.single_eq_of_ne hzj] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hne : ∀ z ∉ P, ∀ p ∈ P, z ≠ p := fun z hz p hp e => hz (e ▸ hp)
  have hBwfar : ∀ z ∉ X, z ∉ P → (B *ᵥ w) z = 0 := fun z hzX hzP => by
    rw [hBw z hzP, neg_eq_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hoff z p (hne z hzP p hp), hfar z hzX hzP p hp, zero_mul]
  have hBwX : ∀ x ∈ X, ‖(B *ᵥ w) x‖ ≤ ∑ q ∈ P, ‖u q‖ := fun x hx => by
    have hxP : x ∉ P := Finset.disjoint_left.1 hXP hx
    rw [hBw x hxP, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [norm_mul, hoff x p (hne x hxP p hp)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hnear p hp x hx)
  have hwX : ∀ x ∈ X, w x = u x := fun x hx => ite_eq_right (Finset.disjoint_left.1 hXP hx)
  have hform : star w ⬝ᵥ (B *ᵥ w) = ∑ x ∈ X, star (w x) * (B *ᵥ w) x := by
    simp only [dotProduct, Pi.star_apply]
    refine (Finset.sum_subset (Finset.subset_univ X) fun z _ hz => ?_).symm
    by_cases hzP : z ∈ P
    · simp [hw, hzP]
    · rw [hBwfar z hz hzP, mul_zero]
  set M := ∑ q ∈ P, ‖u q‖ with hM
  set S := ∑ x ∈ X, ‖u x‖ with hS
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbound : ‖star w ⬝ᵥ (B *ᵥ w)‖ ≤ S * M := by
    rw [hform, hS, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    rw [norm_mul, norm_star, hwX x hx]
    exact mul_le_mul_of_nonneg_left (hBwX x hx) (norm_nonneg _)
  have henergy : R * ∑ x ∈ X, ‖u x‖ ^ 2 ≤ S * M := by
    have h := hdiss w
    have h1 : 0 ≤ ε * ∑ x, ‖w x‖ ^ 2 :=
      mul_nonneg hε.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : ∑ x ∈ X, ‖w x‖ ^ 2 = ∑ x ∈ X, ‖u x‖ ^ 2 :=
      Finset.sum_congr rfl fun x hx => by rw [hwX x hx]
    have h3 : -(star w ⬝ᵥ (B *ᵥ w)).im ≤ ‖star w ⬝ᵥ (B *ᵥ w)‖ :=
      (neg_le_abs _).trans (Complex.abs_im_le_norm _)
    rw [h2] at h
    linarith
  have hfeed : S ≤ 8 / R * M := by
    have hcs : S ^ 2 ≤ 8 * ∑ x ∈ X, ‖u x‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℝ)) fun x => ‖u x‖
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      refine h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hX) ?_)
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      refine le_of_mul_le_mul_left ?_ h0
      calc S * (S * R) = R * S ^ 2 := by ring
        _ ≤ R * (8 * ∑ x ∈ X, ‖u x‖ ^ 2) := by gcongr
        _ = 8 * (R * ∑ x ∈ X, ‖u x‖ ^ 2) := by ring
        _ ≤ 8 * (S * M) := by gcongr
        _ = S * (8 * M) := by ring
  intro p hp
  have hpX : p ∉ X := fun h => Finset.disjoint_left.1 hXP h hp
  have hsplit : (B *ᵥ u) p = (∑ x ∈ X, A p x * u x) + (∑ q ∈ P, A p q * u q) := by
    rw [← Finset.sum_union hXP]
    simp only [mulVec, dotProduct, hrow p hpX]
    refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
    rw [Finset.mem_union, not_or] at hz
    rw [hfar z hz.1 hz.2 p hp, zero_mul]
  rw [hBu] at hsplit
  simp only [huq]
  rw [← hM, hsplit, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x hx => ?_).trans hfeed)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hnear p hp x hx)

end elim

/-! ### The lower bounds of the entry -/

/-- The entry for an edge `i j`, §49.5 [sub:readings-5]: all other neighbours lie in `X`, which has
at most eight sites and the additional damping `-i R`. The bound depends on the size `Λ` of the two
diagonal entries only. -/
theorem edge_entry : ∀ Λ : ℝ, 1 ≤ Λ → ∃ R₀ c : ℝ, 1 ≤ R₀ ∧ 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (A : Matrix V V ℂ) (ε R : ℝ) (i j : V) (X : Finset V), 0 < ε →
    HasHeight ε A → R₀ ≤ R → i ≠ j → i ∉ X → j ∉ X → X.card ≤ 8 → A i j = -1 →
    ‖A i i‖ ≤ Λ → ‖A j j‖ ≤ Λ → (∀ x ∈ X, ‖A i x‖ ≤ 1 ∧ ‖A j x‖ ≤ 1) →
    (∀ x ∉ X, x ≠ i → x ≠ j → A i x = 0 ∧ A j x = 0) →
    c ≤ ‖(A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0)⁻¹ i j‖ := by
  intro Λ hΛ
  refine ⟨32, 1 / (9 * Λ ^ 2), by norm_num, by positivity, ?_⟩
  intro V _ _ A ε R i j X hε hA hR hij hiX hjX hX hAij hAii hAjj hnear hfar
  have hR0 : 0 < R := by linarith
  have hmain := literal_reduce (A := A) (X := X) (P := {i, j}) hA hε hR0 (by simp [hiX, hjX]) hX
    (fun p hp x hx => by
      rcases Finset.mem_insert.1 hp with e | e
      · rw [e]; exact (hnear x hx).1
      · rw [Finset.mem_singleton.1 e]; exact (hnear x hx).2)
    (fun x hxX hxP p hp => by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hxP
      have h := hfar x hxX hxP.1 hxP.2
      rcases Finset.mem_insert.1 hp with e | e
      · rw [e]; exact h.1
      · rw [Finset.mem_singleton.1 e]; exact h.2)
    (j := j) (by simp)
  have hi := hmain i (by simp)
  have hj := hmain j (by simp)
  have hAji : A j i = -1 := (IsSymm.apply hA.symm i j).trans hAij
  rw [Finset.sum_pair hij, Finset.sum_pair hij, Pi.single_eq_of_ne hij, hAij] at hi
  rw [Finset.sum_pair hij, Finset.sum_pair hij, Pi.single_eq_same, hAji] at hj
  generalize (A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0)⁻¹ i j = a at hi hj ⊢
  generalize (A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0)⁻¹ j j = b at hi hj
  have hδ : 8 / R * (‖a‖ + ‖b‖) ≤ 1 / 4 * (‖a‖ + ‖b‖) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hR0]
    linarith
  have h1 : ‖b‖ ≤ Λ * ‖a‖ + 1 / 4 * (‖a‖ + ‖b‖) := by
    have e : b = A i i * a + (0 - (A i i * a + -1 * b)) := by ring
    calc ‖b‖ = ‖A i i * a + (0 - (A i i * a + -1 * b))‖ := congrArg norm e
      _ ≤ ‖A i i * a‖ + ‖0 - (A i i * a + -1 * b)‖ := norm_add_le _ _
      _ ≤ _ := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hAii (norm_nonneg _)) (hi.trans hδ)
  have h2 : 1 ≤ ‖a‖ + Λ * ‖b‖ + 1 / 4 * (‖a‖ + ‖b‖) := by
    have e : (1 : ℂ) = -a + A j j * b + (1 - (-1 * a + A j j * b)) := by ring
    calc (1 : ℝ) = ‖-a + A j j * b + (1 - (-1 * a + A j j * b))‖ := by rw [← e, norm_one]
      _ ≤ ‖-a‖ + ‖A j j * b‖ + ‖1 - (-1 * a + A j j * b)‖ := norm_add₃_le
      _ ≤ _ := by
          rw [norm_neg, norm_mul]
          exact add_le_add (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hAjj (norm_nonneg _))) (hj.trans hδ)
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖b‖ := norm_nonneg _
  have haΛ : ‖a‖ ≤ Λ * ‖a‖ := le_mul_of_one_le_left ha0 hΛ
  have hbΛ : ‖b‖ ≤ Λ * ‖b‖ := le_mul_of_one_le_left hb0 hΛ
  have hΛ2 : ‖a‖ ≤ Λ ^ 2 * ‖a‖ := le_mul_of_one_le_left ha0 (one_le_pow₀ hΛ)
  have h3 : ‖b‖ ≤ 5 / 3 * Λ * ‖a‖ := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hΛ)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The entry for the endpoints of a path `i m j` with `A i j = 0`, §49.5 [sub:readings-5]. -/
theorem corner_entry : ∀ Λ : ℝ, 1 ≤ Λ → ∃ R₀ c : ℝ, 1 ≤ R₀ ∧ 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (A : Matrix V V ℂ) (ε R : ℝ) (i m j : V) (X : Finset V), 0 < ε →
    HasHeight ε A → R₀ ≤ R → i ≠ j → i ≠ m → m ≠ j → i ∉ X → m ∉ X → j ∉ X → X.card ≤ 8 →
    A i m = -1 → A m j = -1 → A i j = 0 → ‖A i i‖ ≤ Λ → ‖A m m‖ ≤ Λ → ‖A j j‖ ≤ Λ →
    (∀ x ∈ X, ‖A i x‖ ≤ 1 ∧ ‖A m x‖ ≤ 1 ∧ ‖A j x‖ ≤ 1) →
    (∀ x ∉ X, x ≠ i → x ≠ m → x ≠ j → A i x = 0 ∧ A m x = 0 ∧ A j x = 0) →
    c ≤ ‖(A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0)⁻¹ i j‖ := by
  intro Λ hΛ
  refine ⟨64 * Λ, 1 / (18 * Λ ^ 3), by linarith, by positivity, ?_⟩
  intro V _ _ A ε R i m j X hε hA hR hij him hmj hiX hmX hjX hX hAim hAmj hAij hAii hAmm hAjj
    hnear hfar
  have hR0 : 0 < R := by linarith
  have hmem : ∀ p ∈ ({i, m, j} : Finset V), p = i ∨ p = m ∨ p = j := fun p hp => by
    simpa using hp
  have hmain := literal_reduce (A := A) (X := X) (P := {i, m, j}) hA hε hR0
    (by simp [hiX, hmX, hjX]) hX
    (fun p hp x hx => by
      rcases hmem p hp with e | e | e <;> rw [e]
      exacts [(hnear x hx).1, (hnear x hx).2.1, (hnear x hx).2.2])
    (fun x hxX hxP p hp => by
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at hxP
      have h := hfar x hxX hxP.1 hxP.2.1 hxP.2.2
      rcases hmem p hp with e | e | e <;> rw [e]
      exacts [h.1, h.2.1, h.2.2])
    (j := j) (by simp)
  have hsum : ∀ f : V → ℂ, ∑ q ∈ ({i, m, j} : Finset V), f q = f i + f m + f j := fun f => by
    rw [Finset.sum_insert (by simp [him, hij]), Finset.sum_pair hmj, add_assoc]
  have hsum' : ∀ f : V → ℝ, ∑ q ∈ ({i, m, j} : Finset V), f q = f i + f m + f j := fun f => by
    rw [Finset.sum_insert (by simp [him, hij]), Finset.sum_pair hmj, add_assoc]
  have hi := hmain i (by simp)
  have hm := hmain m (by simp)
  have hj := hmain j (by simp)
  have hAmi : A m i = -1 := (IsSymm.apply hA.symm i m).trans hAim
  have hAjm : A j m = -1 := (IsSymm.apply hA.symm m j).trans hAmj
  have hAji : A j i = 0 := (IsSymm.apply hA.symm i j).trans hAij
  rw [hsum, hsum', Pi.single_eq_of_ne hij, hAim, hAij] at hi
  rw [hsum, hsum', Pi.single_eq_of_ne hmj, hAmi, hAmj] at hm
  rw [hsum, hsum', Pi.single_eq_same, hAji, hAjm] at hj
  generalize (A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0)⁻¹ i j = a
    at hi hm hj ⊢
  generalize (A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0)⁻¹ m j = b
    at hi hm hj
  generalize (A - diagonal fun x => if x ∈ X then (R : ℂ) * Complex.I else 0)⁻¹ j j = d
    at hi hm hj
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖b‖ := norm_nonneg _
  have hd0 : 0 ≤ ‖d‖ := norm_nonneg _
  set T := 8 / R * (‖a‖ + ‖b‖ + ‖d‖) with hT
  have hT0 : 0 ≤ T := by positivity
  have hΛT : Λ * T ≤ (‖a‖ + ‖b‖ + ‖d‖) / 8 := by
    have h : Λ * (8 / R) ≤ 1 / 8 := by
      rw [mul_div_assoc', div_le_iff₀ hR0]
      linarith
    have h' := mul_le_mul_of_nonneg_right h (add_nonneg (add_nonneg ha0 hb0) hd0)
    rw [mul_assoc, ← hT] at h'
    linarith
  have h1 : ‖b‖ ≤ Λ * ‖a‖ + T := by
    have e : b = A i i * a + (0 - (A i i * a + -1 * b + 0 * d)) := by ring
    calc ‖b‖ = ‖A i i * a + (0 - (A i i * a + -1 * b + 0 * d))‖ := congrArg norm e
      _ ≤ ‖A i i * a‖ + ‖0 - (A i i * a + -1 * b + 0 * d)‖ := norm_add_le _ _
      _ ≤ _ := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right hAii ha0) hi
  have h2 : ‖d‖ ≤ Λ * ‖b‖ + ‖a‖ + T := by
    have e : d = A m m * b + -a + (0 - (-1 * a + A m m * b + -1 * d)) := by ring
    calc ‖d‖ = ‖A m m * b + -a + (0 - (-1 * a + A m m * b + -1 * d))‖ := congrArg norm e
      _ ≤ ‖A m m * b‖ + ‖-a‖ + ‖0 - (-1 * a + A m m * b + -1 * d)‖ := norm_add₃_le
      _ ≤ _ := by
          rw [norm_neg, norm_mul]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hAmm hb0) le_rfl) hm
  have h3 : 1 ≤ ‖b‖ + Λ * ‖d‖ + T := by
    have e : (1 : ℂ) = -b + A j j * d + (1 - (0 * a + -1 * b + A j j * d)) := by ring
    calc (1 : ℝ) = ‖-b + A j j * d + (1 - (0 * a + -1 * b + A j j * d))‖ := by
          rw [← e, norm_one]
      _ ≤ ‖-b‖ + ‖A j j * d‖ + ‖1 - (0 * a + -1 * b + A j j * d)‖ := norm_add₃_le
      _ ≤ _ := by
          rw [norm_neg, norm_mul]
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hAjj hd0)) hj
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΛ1 : Λ ≤ Λ ^ 2 := le_self_pow₀ hΛ two_ne_zero
  have hS : ‖a‖ + ‖b‖ + ‖d‖ ≤ 32 / 5 * Λ ^ 2 * ‖a‖ := by
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + Λ by linarith)
    have h5 := mul_le_mul_of_nonneg_right
      (show Λ ^ 2 + Λ + 2 ≤ 4 * Λ ^ 2 by linarith) ha0
    have h6 := mul_le_mul_of_nonneg_right (show Λ + 2 ≤ 3 * Λ by linarith) hT0
    linarith
  have h7 : 1 ≤ 9 / 8 * Λ * (‖a‖ + ‖b‖ + ‖d‖) := by
    have h4 : ‖b‖ ≤ Λ * ‖b‖ := le_mul_of_one_le_left hb0 hΛ
    have h5 : T ≤ Λ * T := le_mul_of_one_le_left hT0 hΛ
    have h6 : (‖a‖ + ‖b‖ + ‖d‖) ≤ Λ * (‖a‖ + ‖b‖ + ‖d‖) :=
      le_mul_of_one_le_left (add_nonneg (add_nonneg ha0 hb0) hd0) hΛ
    have h8 := mul_nonneg hΛ0 ha0
    linarith
  have h9 := h7.trans (mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 9 / 8 * Λ by positivity))
  have h10 : 0 ≤ Λ ^ 3 * ‖a‖ := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end AndersonEdge.Readings
