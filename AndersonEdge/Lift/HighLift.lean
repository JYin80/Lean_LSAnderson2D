module

public import AndersonEdge.Lift.Weighted

/-!
# The mixed data on the physical grid

§23.3 [sub:warm-lift-3], current tests, and §23.4 [sub:warm-lift-4]: the main term `JC'Jᵗ` of the
mixed tests is a contraction at both exponents, its error is small on inputs from one cell, and the
high data transfer at every order chosen after `b, B`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Probe Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### The weighted norms -/

section Norms

variable {l : ℕ} [NeZero l]

/-- `‖f‖_{4,c} = (∑|f_a|⁴/c_a)^{1/4}`, the norm of (15.1) [eq:F35] on counting vectors. -/
private lemma highLift_four (c : Site l → ℝ) (f : Site l → ℂ) :
    wNorm 4 c f = (∑ a, ‖f a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
  unfold wNorm
  refine congrArg (· ^ (1 / 4 : ℝ)) (Finset.sum_congr rfl fun a _ => ?_)
  rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_mul_eq_div]

/-- `‖f‖_{4/3,c} = (∑c_a^{1/3}|f_a|^{4/3})^{3/4}`, the norm of (15.1) [eq:F35]. -/
private lemma highLift_fourThirds (c : Site l → ℝ) (f : Site l → ℂ) :
    wNorm (4 / 3) c f =
      (∑ a, c a ^ (1 / 3 : ℝ) * ‖f a‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  unfold wNorm
  rw [show (1 - 4 / 3 / 2 : ℝ) = 1 / 3 by norm_num, show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num]

/-- The weighted norms of positive masses are nonnegative. -/
private lemma highLift_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℂ) :
    0 ≤ wNorm p c f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

private lemma highLift_sum_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℂ) :
    0 ≤ ∑ a, ‖f a‖ ^ 4 / c a :=
  Finset.sum_nonneg fun a _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (hc a).le

private lemma highLift_four_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f : Site l → ℂ) :
    wNorm 4 c f ^ 4 = ∑ a, ‖f a‖ ^ 4 / c a := by
  rw [highLift_four, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow (highLift_sum_nonneg hc f) (by norm_num)]

private lemma highLift_four_of {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {f : Site l → ℂ} {Y : ℝ}
    (hY : 0 ≤ Y) (h : ∑ a, ‖f a‖ ^ 4 / c a ≤ Y ^ 4) : wNorm 4 c f ≤ Y := by
  rw [highLift_four]
  refine (Real.rpow_le_rpow (highLift_sum_nonneg hc f) h (by norm_num)).trans_eq ?_
  rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hY (by norm_num)]

/-- A pointwise bound with a constant passes to the `L⁴` norm. -/
private lemma highLift_four_le {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {f g : Site l → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a, ‖f a‖ ≤ M * ‖g a‖) : wNorm 4 c f ≤ M * wNorm 4 c g := by
  refine highLift_four_of hc (mul_nonneg hM (highLift_wNorm_nonneg 4 hc g)) ?_
  rw [mul_pow, highLift_four_pow hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_div_assoc', ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h a) 4) (hc a).le

/-- The `L⁴` norm after a change of the masses by a factor at most `K`. -/
private lemma highLift_four_mass {c d : Site l → ℝ} (hc : ∀ a, 0 < c a) (hd : ∀ a, 0 < d a)
    {K : ℝ} (hK : 1 ≤ K) (h : ∀ a, d a ≤ K * c a) (f : Site l → ℂ) :
    wNorm 4 c f ≤ K * wNorm 4 d f := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine highLift_four_of hc (mul_nonneg hK0 (highLift_wNorm_nonneg 4 hd f)) ?_
  rw [mul_pow, highLift_four_pow hd, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hK4 : K ≤ K ^ 4 := le_self_pow₀ hK (by norm_num)
  have h1 : d a ≤ K ^ 4 * c a := (h a).trans (mul_le_mul_of_nonneg_right hK4 (hc a).le)
  rw [mul_div_assoc', div_le_div_iff₀ (hc a) (hd a)]
  refine le_trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg (f a)) 4))
    (le_of_eq (by ring))

/-- The `L^{4/3}` norm after a change of the masses by a factor at most `K`. -/
private lemma highLift_fourThirds_mass {c d : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (hd : ∀ a, 0 < d a) {K : ℝ} (hK : 1 ≤ K) (h : ∀ a, d a ≤ K * c a) (f : Site l → ℂ) :
    wNorm (4 / 3) d f ≤ K * wNorm (4 / 3) c f := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  rw [highLift_fourThirds, highLift_fourThirds]
  have hterm : ∀ a, d a ^ (1 / 3 : ℝ) * ‖f a‖ ^ (4 / 3 : ℝ) ≤
      K ^ (4 / 3 : ℝ) * (c a ^ (1 / 3 : ℝ) * ‖f a‖ ^ (4 / 3 : ℝ)) := fun a => by
    have h1 : d a ^ (1 / 3 : ℝ) ≤ K ^ (4 / 3 : ℝ) * c a ^ (1 / 3 : ℝ) := by
      refine (Real.rpow_le_rpow (hd a).le (h a) (by norm_num)).trans ?_
      rw [Real.mul_rpow hK0 (hc a).le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK (by norm_num))
        (Real.rpow_nonneg (hc a).le _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)
  have S0 : 0 ≤ ∑ a, c a ^ (1 / 3 : ℝ) * ‖f a‖ ^ (4 / 3 : ℝ) := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hd a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    ((Finset.sum_le_sum fun a _ => hterm a).trans_eq (Finset.mul_sum _ _ _).symm)
    (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hK0 _) S0, ← Real.rpow_mul hK0,
    show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one]

/-- The triangle inequality for the `4,c` norm. -/
private lemma highLift_four_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f g : Site l → ℂ) :
    wNorm 4 c (fun a => f a + g a) ≤ wNorm 4 c f + wNorm 4 c g := by
  have e : ∀ v : Site l → ℂ,
      wNorm 4 c v = (∑ a, (c a ^ (-1 / 4 : ℝ) * ‖v a‖) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := fun v => by
    unfold wNorm
    refine congrArg (· ^ (1 / (4 : ℝ))) (Finset.sum_congr rfl fun a _ => ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le,
      show (-1 / 4 : ℝ) * 4 = 1 - 4 / 2 by norm_num]
  have h0 : ∀ a, 0 ≤ c a ^ (-1 / 4 : ℝ) := fun a => Real.rpow_nonneg (hc a).le _
  rw [e, e, e]
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg Finset.univ (by norm_num : (1 : ℝ) ≤ 4)
    (fun a _ => mul_nonneg (h0 a) (norm_nonneg (f a)))
    (fun a _ => mul_nonneg (h0 a) (norm_nonneg (g a))))
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    Real.rpow_nonneg (mul_nonneg (h0 a) (norm_nonneg _)) _)
    (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  refine Real.rpow_le_rpow (mul_nonneg (h0 a) (norm_nonneg _)) ?_ (by norm_num)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (h0 a)

/-- Hölder on one set of inputs in the weighted density, §23.3 [sub:warm-lift-3]: a bound of the
weighted columns of `T` and of the mass of the set gives the bound from `L^{4/3}` to `L⁴`. -/
private lemma highLift_holder {c φ : Site l → ℝ} (hc : ∀ a, 0 < c a) (hφ : ∀ a, 0 ≤ φ a)
    (T : Matrix (Site l) (Site l) ℂ) (I : Finset (Site l)) (v : Site l → ℂ) {M Q t : ℝ}
    (hQ : 0 ≤ Q) (ht : 0 ≤ t) (hM : ∑ y ∈ I, c y ≤ M)
    (hrow : ∀ y ∈ I, ∑ x, φ x ^ 4 * ‖T x y‖ ^ 4 / (c x * c y ^ 2) ≤ Q) (hMQ : M * Q ≤ t ^ 4) :
    wNorm 4 c (fun x => (φ x : ℂ) * (T *ᵥ restrictTo I v) x) ≤
      t * wNorm (4 / 3) c (restrictTo I v) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ y ∈ I, c y ^ (1 / 3 : ℝ) * ‖v y‖ ^ (4 / 3 : ℝ) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun y _ =>
    mul_nonneg (Real.rpow_nonneg (hc y).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hN : wNorm (4 / 3) c (restrictTo I v) = S ^ (3 / 4 : ℝ) := by
    rw [highLift_fourThirds]
    refine congrArg (· ^ (3 / 4 : ℝ)) ?_
    have e : ∀ y, c y ^ (1 / 3 : ℝ) * ‖restrictTo I v y‖ ^ (4 / 3 : ℝ) =
        if y ∈ I then c y ^ (1 / 3 : ℝ) * ‖v y‖ ^ (4 / 3 : ℝ) else 0 := fun y => by
      unfold restrictTo
      split_ifs
      · rfl
      · rw [norm_zero, Real.zero_rpow (by norm_num), mul_zero]
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_ite_mem, Finset.univ_inter, hS]
  have N0 : 0 ≤ wNorm (4 / 3) c (restrictTo I v) := highLift_wNorm_nonneg _ hc _
  have N4 : wNorm (4 / 3) c (restrictTo I v) ^ 4 = S ^ 3 := by
    rw [hN, ← Real.rpow_mul_natCast S0, show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  have hx : ∀ x, ‖(T *ᵥ restrictTo I v) x‖ ^ 4 ≤
      (∑ y ∈ I, ‖T x y‖ ^ 4 / c y) * wNorm (4 / 3) c (restrictTo I v) ^ 4 := fun x => by
    have h1 : ‖(T *ᵥ restrictTo I v) x‖ ≤
        ∑ y ∈ I, (‖T x y‖ * c y ^ (-(1 / 4) : ℝ)) * (c y ^ (1 / 4 : ℝ) * ‖v y‖) := by
      have e : (T *ᵥ restrictTo I v) x = ∑ y ∈ I, T x y * v y := by
        have e1 : ∀ y, T x y * restrictTo I v y = if y ∈ I then T x y * v y else 0 := fun y => by
          unfold restrictTo
          split_ifs
          · rfl
          · rw [mul_zero]
        unfold Matrix.mulVec dotProduct
        rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_ite_mem, Finset.univ_inter]
      rw [e]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
      have e2 : c y ^ (-(1 / 4) : ℝ) * c y ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add (hc y), neg_add_cancel, Real.rpow_zero]
      rw [norm_mul]
      linear_combination (-(‖T x y‖ * ‖v y‖)) * e2
    have h2 := Real.inner_le_Lp_mul_Lq_of_nonneg I (p := 4) (q := 4 / 3)
      (f := fun y => ‖T x y‖ * c y ^ (-(1 / 4) : ℝ)) (g := fun y => c y ^ (1 / 4 : ℝ) * ‖v y‖)
      (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
      (fun y _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (hc y).le _))
      (fun y _ => mul_nonneg (Real.rpow_nonneg (hc y).le _) (norm_nonneg _))
    have e3 : ∀ y, (‖T x y‖ * c y ^ (-(1 / 4) : ℝ)) ^ (4 : ℝ) = ‖T x y‖ ^ 4 / c y := fun y => by
      rw [Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (hc y).le _), ← Real.rpow_mul (hc y).le,
        show (-(1 / 4) : ℝ) * 4 = -1 by norm_num, Real.rpow_neg_one,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    have e4 : ∀ y, (c y ^ (1 / 4 : ℝ) * ‖v y‖) ^ (4 / 3 : ℝ) =
        c y ^ (1 / 3 : ℝ) * ‖v y‖ ^ (4 / 3 : ℝ) := fun y => by
      rw [Real.mul_rpow (Real.rpow_nonneg (hc y).le _) (norm_nonneg _), ← Real.rpow_mul (hc y).le,
        show (1 / 4 : ℝ) * (4 / 3) = 1 / 3 by norm_num]
    simp only [e3, e4] at h2
    rw [← hS] at h2
    obtain ⟨A, hA⟩ : ∃ A, A = ∑ y ∈ I, ‖T x y‖ ^ 4 / c y := ⟨_, rfl⟩
    have A0 : 0 ≤ A := hA ▸ Finset.sum_nonneg fun y _ =>
      div_nonneg (pow_nonneg (norm_nonneg _) _) (hc y).le
    rw [← hA] at h2 ⊢
    refine (pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 4).trans_eq ?_
    rw [N4, mul_pow, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow A0 (by norm_num), show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num,
      ← Real.rpow_mul_natCast S0, show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  refine highLift_four_of hc (mul_nonneg ht N0) ?_
  obtain ⟨N, hNd⟩ : ∃ N, N = wNorm (4 / 3) c (restrictTo I v) := ⟨_, rfl⟩
  rw [← hNd] at hx ⊢
  have term : ∀ x, ‖(φ x : ℂ) * (T *ᵥ restrictTo I v) x‖ ^ 4 / c x ≤
      (∑ y ∈ I, c y * (φ x ^ 4 * ‖T x y‖ ^ 4 / (c x * c y ^ 2))) * N ^ 4 := fun x => by
    rw [norm_mul, Complex.norm_of_nonneg (hφ x), mul_pow]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hx x) (pow_nonneg (hφ x) 4))
      (hc x).le).trans_eq ?_
    have e : ∑ y ∈ I, c y * (φ x ^ 4 * ‖T x y‖ ^ 4 / (c x * c y ^ 2)) =
        φ x ^ 4 * (∑ y ∈ I, ‖T x y‖ ^ 4 / c y) / c x := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 := (hc x).ne'
      have h2 := (hc y).ne'
      field_simp
    rw [e]
    ring
  refine (Finset.sum_le_sum fun x _ => term x).trans ?_
  rw [← Finset.sum_mul, Finset.sum_comm, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (hNd ▸ pow_nonneg N0 4)
  refine le_trans ?_ hMQ
  refine (Finset.sum_le_sum (g := fun y => c y * Q) fun y hy => ?_).trans ?_
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow y hy) (hc y).le
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hM hQ

end Norms

/-! ### The main term -/

/-- The main term of the mixed tests, §23.3 [sub:warm-lift-3]: with the masses `ĉ = c'/N`, the lift
`JS'Jᵗ` has the same weighted bound from `L^{4/3}` to `L⁴` on inputs supported above `U` as `S'` on
inputs supported in `U`. -/
theorem liftJ_mixed {l l' : ℕ} [NeZero l] [NeZero l'] {a₀ : ZMod l → ZMod l'}
    (ha : Function.Surjective a₀) {c' φ : Site l' → ℝ} (hc : ∀ a, 0 < c' a) (hφ : ∀ a, 0 ≤ φ a)
    {S' : Matrix (Site l') (Site l') ℂ} {U : Finset (Site l')} {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ v : Site l' → ℂ, (∀ a ∉ U, v a = 0) →
      wNorm 4 c' (fun a => (φ a : ℂ) * (S' *ᵥ v) a) ≤ C * wNorm (4 / 3) c' v) :
    ∀ v : Site l → ℂ, (∀ x, fibreSite a₀ x ∉ U → v x = 0) →
      wNorm 4 (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x))
          (fun x => (φ (fibreSite a₀ x) : ℂ) * (liftJ a₀ S' *ᵥ v) x) ≤
        C * wNorm (4 / 3) (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) v := by
  intro v hv
  have hN : ∀ b, (0 : ℝ) < fibreCard a₀ b := fun b => by
    obtain ⟨s, hs⟩ := ha b.1
    obtain ⟨s', hs'⟩ := ha b.2
    have h : (s, s') ∈ Finset.univ.filter fun x => fibreSite a₀ x = b :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext hs hs'⟩
    exact_mod_cast Finset.card_pos.2 ⟨_, h⟩
  have hchat : ∀ x, 0 < c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x) := fun x =>
    div_pos (hc _) (hN _)
  obtain ⟨w, hw⟩ : ∃ w : Site l' → ℂ, w = fun b =>
      ∑ y with fibreSite a₀ y = b, v y / (Real.sqrt (fibreCard a₀ b) : ℂ) := ⟨_, rfl⟩
  have e1 : ∀ x, (liftJ a₀ S' *ᵥ v) x =
      (S' *ᵥ w) (fibreSite a₀ x) / (Real.sqrt (fibreCard a₀ (fibreSite a₀ x)) : ℂ) := fun x => by
    simp only [Matrix.mulVec, dotProduct, liftJ, Matrix.of_apply]
    rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀), Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hw]
    dsimp only
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.1 hy).2]
    push_cast
    ring
  have left : wNorm 4 (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x))
      (fun x => (φ (fibreSite a₀ x) : ℂ) * (liftJ a₀ S' *ᵥ v) x) =
      wNorm 4 c' (fun a => (φ a : ℂ) * (S' *ᵥ w) a) := by
    rw [highLift_four, highLift_four]
    refine congrArg (· ^ (1 / 4 : ℝ)) ?_
    rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h : ∀ x ∈ Finset.univ.filter (fun x => fibreSite a₀ x = b),
        ‖(φ (fibreSite a₀ x) : ℂ) * (liftJ a₀ S' *ᵥ v) x‖ ^ 4 /
            (c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) =
          (‖(φ b : ℂ) * (S' *ᵥ w) b‖ ^ 4 / c' b) / fibreCard a₀ b := fun x hx => by
      have s4 : Real.sqrt (fibreCard a₀ b) ^ 4 = (fibreCard a₀ b : ℝ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (hN b).le]
      rw [e1, (Finset.mem_filter.1 hx).2, mul_div_assoc', norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, s4]
      have h1 := (hN b).ne'
      have h2 := (hc b).ne'
      field_simp
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (hN b).ne'
  have hwU : ∀ b ∉ U, w b = 0 := fun b hb => by
    rw [hw]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [hv y (by rw [(Finset.mem_filter.1 hy).2]; exact hb), zero_div]
  have right : wNorm (4 / 3) c' w ≤
      wNorm (4 / 3) (fun x => c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) v := by
    rw [highLift_fourThirds, highLift_fourThirds]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) ?_
      (by norm_num)
    rw [← Finset.sum_fiberwise Finset.univ (fibreSite a₀) fun x =>
      (c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) ^ (1 / 3 : ℝ) * ‖v x‖ ^ (4 / 3 : ℝ)]
    refine Finset.sum_le_sum fun b _ => ?_
    obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = (fibreCard a₀ b : ℝ) := ⟨_, rfl⟩
    have N0 : 0 < N := hNd ▸ hN b
    have hcard : ((Finset.univ.filter fun y => fibreSite a₀ y = b).card : ℝ) = N := hNd ▸ rfl
    have r0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have hwb : ‖w b‖ ≤ (∑ y with fibreSite a₀ y = b, ‖v y‖) / Real.sqrt N := by
      rw [hw, Finset.sum_div]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hNd]
    have sum0 : 0 ≤ ∑ y with fibreSite a₀ y = b, ‖v y‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have pm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
      (Finset.univ.filter fun y => fibreSite a₀ y = b) (f := fun y => ‖v y‖) (p := 4 / 3)
      (by norm_num) (fun _ _ => norm_nonneg _)
    rw [hcard, show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] at pm
    have sq : Real.sqrt N ^ (4 / 3 : ℝ) = N ^ (2 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul N0.le]
      norm_num
    have h1 : ‖w b‖ ^ (4 / 3 : ℝ) ≤
        N ^ (1 / 3 : ℝ) * (∑ y with fibreSite a₀ y = b, ‖v y‖ ^ (4 / 3 : ℝ)) /
          N ^ (2 / 3 : ℝ) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hwb (by norm_num)).trans ?_
      rw [Real.div_rpow sum0 r0, sq]
      exact div_le_div_of_nonneg_right pm (Real.rpow_nonneg N0.le _)
    have h2 : ∀ x ∈ Finset.univ.filter (fun x => fibreSite a₀ x = b),
        (c' (fibreSite a₀ x) / fibreCard a₀ (fibreSite a₀ x)) ^ (1 / 3 : ℝ) *
            ‖v x‖ ^ (4 / 3 : ℝ) =
          (c' b / N) ^ (1 / 3 : ℝ) * ‖v x‖ ^ (4 / 3 : ℝ) := fun x hx => by
      rw [(Finset.mem_filter.1 hx).2, hNd]
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (hc b).le _)).trans_eq ?_
    have e3 : (c' b / N) ^ (1 / 3 : ℝ) =
        c' b ^ (1 / 3 : ℝ) * (N ^ (1 / 3 : ℝ) / N ^ (2 / 3 : ℝ)) := by
      have e4 : N ^ (1 / 3 : ℝ) / N ^ (2 / 3 : ℝ) = (N ^ (1 / 3 : ℝ))⁻¹ := by
        rw [← Real.rpow_sub N0, ← Real.rpow_neg N0.le]
        norm_num
      rw [e4, Real.div_rpow (hc b).le N0.le, div_eq_mul_inv]
    rw [e3]
    ring
  rw [left]
  exact (hS w hwU).trans (mul_le_mul_of_nonneg_left right hC)

/-! ### The order of choices -/

/-- A statement with the order of choices of §23.4 [sub:warm-lift-4] holds at any function of the
order. -/
private lemma highLift_reindex {c : LiftPar}
    {S : ℕ → ∀ (l l' : ℕ) [NeZero l] [NeZero l'], LiftData l l' → Prop} (h : LiftFor c S)
    (f : ℕ → ℕ) : LiftFor c fun k => S (f k) := by
  obtain ⟨D, b₀, h⟩ := h
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, h⟩ := h b hb
  exact ⟨B₀, fun B hB k => h B hB (f k)⟩

/-- A consequence at each point, for `B` large and then `u` large after the order, keeps the order
of choices of §23.4 [sub:warm-lift-4]. -/
private lemma highLift_imp {c : LiftPar}
    {S T : ℕ → ∀ (l l' : ℕ) [NeZero l] [NeZero l'], LiftData l l' → Prop} (h : LiftFor c S)
    (B₁ : ℝ) (hST : ∀ k, ∃ u₁ : ℝ, ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l')
      (b B D : ℝ), B₁ ≤ B → u₁ ≤ P.u → P.Ok c b B D → S k l l' P → T k l l' P) : LiftFor c T := by
  obtain ⟨D, b₀, h⟩ := h
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, h⟩ := h b hb
  refine ⟨max B₀ B₁, fun B hB k => ?_⟩
  obtain ⟨u₀, h⟩ := h B ((le_max_left _ _).trans hB) k
  obtain ⟨u₁, hST⟩ := hST k
  exact ⟨max u₀ u₁, fun l l' _ _ P hu hP => hST l l' P b B D ((le_max_right _ _).trans hB)
    ((le_max_right _ _).trans hu) hP (h l l' P ((le_max_left _ _).trans hu) hP)⟩

/-! ### The moments -/

/-- `t^n ≤ (1 − n/N) + (n/N)t^N` for `t ≥ 0` and `n ≤ N`. -/
private lemma highLift_amgm {t : ℝ} (ht : 0 ≤ t) {n N : ℕ} (hn : n ≤ N) (hN : 0 < N) :
    t ^ n ≤ (1 - n / N) + n / N * t ^ N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have w1 : (n : ℝ) / N ≤ 1 := (div_le_one hN0).2 (Nat.cast_le.2 hn)
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - n / N) (w₂ := n / N) (p₁ := 1)
    (p₂ := t ^ N) (sub_nonneg.2 w1) (div_nonneg (Nat.cast_nonneg _) hN0.le) zero_le_one
    (pow_nonneg ht _) (sub_add_cancel _ _)
  have e : (t ^ N) ^ ((n : ℝ) / N) = t ^ n := by
    rw [← Real.rpow_natCast_mul ht, mul_div_cancel₀ _ hN0.ne', Real.rpow_natCast]
  rwa [Real.one_rpow, one_mul, e, mul_one] at h

/-- The moments `J_n` with `n ≤ N` are bounded by a common bound of `J_0` and `J_N`, for the
incoming moments of §23.4 [sub:warm-lift-4]. -/
private lemma highLift_interp {l : ℕ} [NeZero l] (d : RespData l) (hh : 0 ≤ d.h) {K : ℝ}
    {n N : ℕ} (h0 : d.J 0 ≤ K) (hN : d.J N ≤ K) (hn : n ≤ N) : d.J n ≤ K := by
  rcases Nat.eq_zero_or_pos N with h | h
  · rwa [show n = 0 by omega]
  refine ciSup_le fun a => ?_
  have m0 : ∀ b, 0 ≤ d.mass b := fun b => mul_nonneg hh (sq_nonneg _)
  have row : ∀ k : ℕ, ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2 ≤ d.J k := fun k =>
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * k) * d.D a b ^ 2)
      (Finite.bddAbove_range _) a
  have lam0 : (0 : ℝ) ≤ n / N := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have lam1 : (n : ℝ) / N ≤ 1 := (div_le_one (Nat.cast_pos.2 h)).2 (Nat.cast_le.2 hn)
  have term : ∀ b, d.mass b * d.rho a b ^ (2 * n) * d.D a b ^ 2 ≤
      (1 - n / N) * (d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2) +
        n / N * (d.mass b * d.rho a b ^ (2 * N) * d.D a b ^ 2) := fun b => by
    have h1 := highLift_amgm (sq_nonneg (d.rho a b)) hn h
    rw [← pow_mul, ← pow_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (m0 b) (sq_nonneg (d.D a b)))
    rw [mul_zero, pow_zero, mul_one]
    linear_combination h2
  refine (Finset.sum_le_sum fun b _ => term b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have A := mul_le_mul_of_nonneg_left ((row 0).trans h0) (sub_nonneg.2 lam1)
  have B := mul_le_mul_of_nonneg_left ((row N).trans hN) lam0
  linear_combination A + B

/-- The premise on the incoming moments at an order holds at every smaller order. -/
private lemma highLift_mom {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    {M N : ℕ} (h : P.MomIn' c M) (hNM : N ≤ M) (hh : 0 ≤ P.dat'.h) : P.MomIn' c N :=
  ⟨⟨h.1.1, highLift_interp P.dat' hh h.1.1 h.1.2 (by omega)⟩, h.2⟩

/-- The row of `J_n` of a state in the entries of the kernel: the summand of (23.15) [eq:G54]. -/
private lemma highLift_row {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (n : ℕ) (a : Site l) :
    d.h * d.m ^ 2 / d.y a ^ 2 * ∑ b, d.rho a b ^ (2 * n) * ‖d.G a b‖ ^ 4 ≤ d.J n := by
  have hh : 0 < d.h := div_pos hβ hm
  have term : ∀ b, d.mass b * d.rho a b ^ (2 * n) * d.D a b ^ 2 =
      d.h * d.m ^ 2 / d.y a ^ 2 * (d.rho a b ^ (2 * n) * ‖d.G a b‖ ^ 4) := fun b => by
    have eβ : d.β = d.h * d.m := by
      unfold RespData.h
      field_simp
    have eC : ‖d.C a b‖ = d.β * Real.sqrt (d.y a) * ‖d.G a b‖ * Real.sqrt (d.y b) := by
      unfold RespData.C
      rw [Matrix.of_apply, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have ha := hy a
    have hb := hy b
    have eD : d.D a b = d.m * ‖d.G a b‖ ^ 2 / (d.y a * d.y b) := by
      unfold RespData.D RespData.mass
      rw [eC, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, eβ]
      field_simp
    rw [eD]
    unfold RespData.mass
    field_simp
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun b _ => term b]
  exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * n) * d.D a b ^ 2)
    (Finite.bddAbove_range _) a

/-! ### The states at one point -/

/-- A state of size `u` with the width of §23 [sec:warm-lift]: `h_s = h²/u^{62}`,
`β = h²/u^{61}` and `ρ = h·dist/u^{31}`. -/
private lemma highLift_state {l : ℕ} [NeZero l] {u h : ℝ} (hu : 0 < u) (hh : 0 < h)
    {d : RespData l} (hm : d.m = u) (hβ : d.β = warmBeta u h) :
    d.h = h ^ 2 / u ^ 62 ∧ d.β = h ^ 2 / u ^ 61 ∧
      ∀ x y, d.rho x y = h * (torusDist x y : ℝ) / u ^ 31 := by
  have hexp : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log hu]
  have hb : d.β = h ^ 2 / u ^ 61 := by
    rw [hβ]
    unfold warmBeta
    rw [hexp]
    field_simp
  have hs : d.h = h ^ 2 / u ^ 62 := by
    unfold RespData.h
    rw [hb, hm]
    field_simp
  refine ⟨hs, hb, fun x y => ?_⟩
  have e : Anderson2D.torusDist x y = torusDist x y := rfl
  have h1 : h ^ 2 / u ^ 62 = (h / u ^ 31) ^ 2 := by
    rw [div_pow, ← pow_mul]
  unfold RespData.rho
  rw [e, hs, h1, Real.sqrt_sq (div_nonneg hh.le (pow_nonneg hu.le _))]
  ring

/-- The two states of §23.3 [sub:warm-lift-3] at one point: the size, the widths, the primed kernel
and the imaginary parts of the primed field. -/
private lemma highLift_point {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) {b B D : ℝ} (hP : P.Ok c b B D) (hu : 1 ≤ P.u) :
    P.dat.m = P.u ∧ P.dat.β = warmBeta P.u P.h ∧ P.dat'.m = P.u ∧ P.dat'.β = warmBeta P.u P.h' ∧
      P.dat'.G = P.pen'⁻¹ ∧
      ∀ a, c.ym / 2 ≤ P.dat'.y a ∧ P.dat'.y a ≤ 3 * c.Yp / 2 := by
  have y0 := hc.center.1
  have hh := hP.grid.scale.mesh.1
  obtain ⟨-, -, hν, hG, hm', hβ'⟩ := point_host hc hu hP.grid hP.host
  have hm : P.dat.m = P.u := by
    unfold LiftData.dat stateData'
    exact one_div_one_div _
  have hβ : P.dat.β = warmBeta P.u P.h := by
    unfold LiftData.dat stateData'
    exact (point_scale (l := l) hu hh).2.1.symm
  refine ⟨hm, hβ, hm', hβ', hG, fun a => ?_⟩
  have e : P.dat'.y a = (P.ν a).im := by
    unfold RespData.y
    rw [hν]
  have h := (Complex.abs_im_le_norm _).trans (hP.host.near.2.2 a)
  rw [Complex.sub_im] at h
  have h1 := abs_le.1 h
  have := hc.center.2
  rw [e]
  exact ⟨by linarith [hP.host.near.2.1, hP.host.center.1, h1.1],
    by linarith [hP.host.near.2.1, hP.host.center.2.1, h1.2]⟩

/-- The kernel of a complex symmetric pencil is symmetric. -/
private lemma highLift_inv_symm {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} (hH : Hᵀ = H)
    (E β : ℝ) (ν : Site l → ℂ) (x y : Site l) :
    (fieldPencil H E β ν)⁻¹ x y = (fieldPencil H E β ν)⁻¹ y x := by
  have h : (fieldPencil H E β ν)ᵀ = fieldPencil H E β ν := by
    unfold fieldPencil
    rw [transpose_sub, transpose_sub, transpose_smul, transpose_smul, transpose_one,
      diagonal_transpose, hH]
  have h2 := congrFun (congrFun (transpose_nonsing_inv (fieldPencil H E β ν)) y) x
  rw [h, transpose_apply] at h2
  exact h2

/-- A Hermitian matrix with real entries is symmetric. -/
private lemma highLift_transpose {l : ℕ} {M : Matrix (Site l) (Site l) ℂ} (hM : M.IsHermitian)
    (hr : ∀ x y, (M x y).im = 0) : Mᵀ = M := by
  ext x y
  rw [transpose_apply, ← hM.apply x y, Complex.star_def, Complex.conj_eq_iff_im.2 (hr y x)]

/-- The kernels `G` and `G'` of §23.3 [sub:warm-lift-3] are symmetric. -/
private lemma highLift_sym {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hH : P.Host c) (hbase' : RealSym P.base') (hG' : P.dat'.G = P.pen'⁻¹) :
    (∀ x y, P.dat.G x y = P.dat.G y x) ∧ ∀ a b, P.dat'.G a b = P.dat'.G b a := by
  have hdiag : ∀ {n : ℕ} [NeZero n] (A : Matrix (Site n) (Site n) ℂ) (X : Site n → ℝ), Aᵀ = A →
      (respHam' A X)ᵀ = respHam' A X := fun A X hA => by
    unfold respHam'
    rw [transpose_add, diagonal_transpose, hA]
  have hhop : (Anderson2D.hopping l)ᵀ = Anderson2D.hopping l := by
    refine highLift_transpose hopping_isHermitian fun x y => ?_
    simp only [Anderson2D.hopping, Matrix.of_apply]
    split_ifs <;> simp
  have hlift : ∀ j, (liftMat P.a₀ (P.Bl j))ᵀ = liftMat P.a₀ (P.Bl j) := fun j => by
    have h := highLift_transpose (hH.layers.real j).1 (hH.layers.real j).2
    unfold liftMat
    rw [transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]
  have hbase : P.baseᵀ = P.base := by
    unfold LiftData.base LiftData.resid residSum
    rw [transpose_sub, transpose_add, transpose_sum, diagonal_transpose, hhop]
    simp only [hlift]
  refine ⟨fun x y => ?_, fun a b => ?_⟩
  · have e : P.dat.G = (fieldPencil (respHam' P.base P.X) (4 - P.d)
        (Anderson2D.Grid.remVar (1 / P.u) (liftTime P.u P.h))
        (rootField' P.base (4 - P.d) (1 / P.u) (P.X, liftTime P.u P.h)))⁻¹ := by
      simp only [LiftData.dat, stateData', stateG']
    rw [e]
    exact highLift_inv_symm (hdiag _ _ hbase) _ _ _ _ _
  · rw [hG']
    unfold LiftData.pen'
    exact highLift_inv_symm (hdiag _ _ (highLift_transpose hbase'.1 hbase'.2)) _ _ _ _ _

/-- The two orientations of §23.3 [sub:warm-lift-3] have entries of the same size, since `G` and
`G'` are symmetric. -/
private lemma highLift_orient {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'}
    (hG : ∀ x y, P.dat.G x y = P.dat.G y x) (hG' : ∀ a b, P.dat'.G a b = P.dat'.G b a) :
    ∀ S ∈ ({(P.dat.C, P.dat'.C), (P.dat.Cᴴ, P.dat'.Cᴴ)} :
        Set (Matrix (Site l) (Site l) ℂ × Matrix (Site l') (Site l') ℂ)),
      ∀ x y, ‖(S.1 - liftJ P.a₀ S.2) x y‖ = ‖(P.dat.C - liftJ P.a₀ P.dat'.C) x y‖ := by
  have hC : ∀ x y, P.dat.C y x = P.dat.C x y := fun x y => by
    unfold RespData.C
    rw [Matrix.of_apply, Matrix.of_apply, hG y x]
    ring
  have hC' : ∀ a b, P.dat'.C b a = P.dat'.C a b := fun a b => by
    unfold RespData.C
    rw [Matrix.of_apply, Matrix.of_apply, hG' b a]
    ring
  intro S hS x y
  rcases hS with rfl | rfl
  · rfl
  have e : (P.dat.Cᴴ - liftJ P.a₀ P.dat'.Cᴴ) x y =
      star ((P.dat.C - liftJ P.a₀ P.dat'.C) x y) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, star_sub, conjTranspose_apply, hC]
    simp only [liftJ, Matrix.of_apply, conjTranspose_apply]
    rw [hC']
    simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
  change ‖(P.dat.Cᴴ - liftJ P.a₀ P.dat'.Cᴴ) x y‖ = _
  rw [e, norm_star]

/-! ### The kernel of the error -/

/-- A factor with `θ⁴rs = 1` and `r, s` close to one is close to one. -/
private lemma highLift_theta {θ r s ε : ℝ} (hθ : 0 ≤ θ) (h4 : θ ^ 4 * (r * s) = 1)
    (hr : |r - 1| ≤ ε) (hs : |s - 1| ≤ ε) (hε : ε ≤ 1 / 64) : |θ - 1| ≤ 4 * ε := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hr
  have r1 := abs_le.1 hr
  have s1 := abs_le.1 hs
  have rs : 3 / 4 ≤ r * s := by
    have := mul_le_mul (show 63 / 64 ≤ r by linarith) (show 63 / 64 ≤ s by linarith)
      (by norm_num) (by linarith)
    linarith
  have h1 : |1 - r * s| ≤ 3 * ε := by
    have e : 1 - r * s = (1 - r) + r * (1 - s) := by ring
    have r0 : 0 ≤ r := by linarith
    have a1 : |1 - r| ≤ ε := by rwa [abs_sub_comm]
    have a2 : |1 - s| ≤ ε := by rwa [abs_sub_comm]
    have a3 : |r * (1 - s)| ≤ 2 * ε := by
      rw [abs_mul, abs_of_nonneg r0]
      exact mul_le_mul (by linarith) a2 (abs_nonneg _) zero_le_two
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  have h2 : |θ ^ 4 - 1| * (r * s) ≤ 3 * ε := by
    have e : (θ ^ 4 - 1) * (r * s) = 1 - r * s := by rw [sub_mul, h4, one_mul]
    rwa [← abs_of_nonneg (show 0 ≤ r * s by linarith), ← abs_mul, e]
  have h3 : |θ ^ 4 - 1| ≤ 4 * ε := by
    have := mul_le_mul_of_nonneg_left rs (abs_nonneg (θ ^ 4 - 1))
    linarith
  refine le_trans ?_ h3
  have e : θ ^ 4 - 1 = (θ - 1) * ((θ + 1) * (θ ^ 2 + 1)) := by ring
  rw [e, abs_mul]
  refine le_mul_of_one_le_right (abs_nonneg _) ?_
  have p : (1 : ℝ) ≤ (θ + 1) * (θ ^ 2 + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [sq_nonneg θ])
  exact p.trans (le_abs_self _)

/-- `C − JC'Jᵗ = β√(yy)(E + (1 − θθ)G')` in size, with `θ` close to one by the comparison of the
masses, before (23.15) [eq:G54]. -/
private lemma highLift_diff {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) {b B D : ℝ} (hP : P.Ok c b B D) (hu : 1 ≤ P.u) {ε : ℝ} (hε : ε ≤ 1 / 64)
    (hη : P.η ≤ ε)
    (hM : ∀ x, 0 < P.chat x ∧ |P.dat.mass x - P.chat x| ≤ ε * P.chat x ∧
      c.ym / 4 ≤ P.dat.y x ∧ P.dat.y x ≤ 2 * c.Yp) (x y : Site l) :
    ‖(P.dat.C - liftJ P.a₀ P.dat'.C) x y‖ ≤
      P.h ^ 2 / P.u ^ 61 * Real.sqrt (P.dat.y x) * Real.sqrt (P.dat.y y) *
        (‖P.err x y‖ + 12 * ε * ‖P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ y)‖) := by
  have y0 := hc.center.1
  have hu0 : 0 < P.u := by linarith
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  obtain ⟨hm, hβ, hm', hβ', -, hy'⟩ := highLift_point hc hP hu
  obtain ⟨hs, hb, -⟩ := highLift_state hu0 hh hm hβ
  obtain ⟨hs', hb', -⟩ := highLift_state hu0 hh' hm' hβ'
  have ypos : ∀ x, 0 < P.dat.y x := fun x => lt_of_lt_of_le (by linarith) (hM x).2.2.1
  have ypos' : ∀ a, 0 < P.dat'.y a := fun a => lt_of_lt_of_le (by linarith) (hy' a).1
  have hN : ∀ x, (0 : ℝ) < fibreCard P.a₀ (fibreSite P.a₀ x) := fun x => by
    have : 0 < fibreCard P.a₀ (fibreSite P.a₀ x) := by
      unfold fibreCard
      exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    exact_mod_cast this
  -- the factor of one site
  obtain ⟨θ, hθ⟩ : ∃ θ : Site l → ℝ, θ = fun x =>
      P.h' * Real.sqrt (P.dat'.y (fibreSite P.a₀ x)) /
        (P.h * Real.sqrt (P.dat.y x) * Real.sqrt (fibreCard P.a₀ (fibreSite P.a₀ x))) := ⟨_, rfl⟩
  have θ0 : ∀ x, 0 ≤ θ x := fun x => by
    rw [hθ]
    exact div_nonneg (mul_nonneg hh'.le (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg hh.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans ((hP.grid.map.dist x x).trans hη)
  have θ1 : ∀ x, |θ x - 1| ≤ 4 * ε := fun x => by
    have yx := ypos x
    have y'x := ypos' (fibreSite P.a₀ x)
    have Nx := hN x
    have r1 : |P.dat.mass x / P.chat x - 1| ≤ ε := by
      have c0 := (hM x).1
      rw [div_sub_one c0.ne', abs_div, abs_of_pos c0, div_le_iff₀ c0]
      exact (hM x).2.1
    have s1 : |P.h ^ 2 * fibreCard P.a₀ (fibreSite P.a₀ x) / P.h' ^ 2 - 1| ≤ ε := by
      have q : 0 < P.h' ^ 2 := pow_pos hh' 2
      rw [div_sub_one q.ne', abs_div, abs_of_pos q, div_le_iff₀ q]
      exact (hP.grid.map.count _).trans (mul_le_mul_of_nonneg_right hη q.le)
    refine highLift_theta (θ0 x) ?_ r1 s1 hε
    have sq : θ x ^ 2 = P.h' ^ 2 * P.dat'.y (fibreSite P.a₀ x) /
        (P.h ^ 2 * P.dat.y x * fibreCard P.a₀ (fibreSite P.a₀ x)) := by
      rw [hθ]
      simp only
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt y'x.le, Real.sq_sqrt yx.le,
        Real.sq_sqrt Nx.le]
    have emass : P.dat.mass x = P.h ^ 2 / P.u ^ 62 * P.dat.y x ^ 2 := by
      unfold RespData.mass
      rw [hs]
    have echat : P.chat x = P.h' ^ 2 / P.u ^ 62 * P.dat'.y (fibreSite P.a₀ x) ^ 2 /
        fibreCard P.a₀ (fibreSite P.a₀ x) := by
      unfold LiftData.chat RespData.mass
      rw [hs']
    rw [show θ x ^ 4 = (θ x ^ 2) ^ 2 by ring, sq, emass, echat]
    have a1 := hh.ne'
    have a2 := hh'.ne'
    have a3 := yx.ne'
    have a4 := y'x.ne'
    have a5 := Nx.ne'
    have a6 := hu0.ne'
    field_simp
  have τ : |1 - θ x * θ y| ≤ 12 * ε := by
    have a := θ1 x
    have b' := θ1 y
    have e : 1 - θ x * θ y = (1 - θ x) + θ x * (1 - θ y) := by ring
    have t1 : |1 - θ x| ≤ 4 * ε := by rwa [abs_sub_comm]
    have t2 : |1 - θ y| ≤ 4 * ε := by rwa [abs_sub_comm]
    have t3 : θ x ≤ 2 := by linarith [(abs_le.1 a).2]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (θ0 x)]
    have := mul_le_mul t3 t2 (abs_nonneg _) zero_le_two
    linarith
  -- the identity of the two kernels
  obtain ⟨β, hβd⟩ : ∃ β, β = P.h ^ 2 / P.u ^ 61 := ⟨_, rfl⟩
  have β0 : 0 ≤ β := hβd ▸ div_nonneg (sq_nonneg _) (pow_nonneg hu0.le _)
  have key : β * Real.sqrt (P.dat.y x) * Real.sqrt (P.dat.y y) * (θ x * θ y) =
      P.h' ^ 2 / P.u ^ 61 * Real.sqrt (P.dat'.y (fibreSite P.a₀ x)) *
        Real.sqrt (P.dat'.y (fibreSite P.a₀ y)) /
          (Real.sqrt (fibreCard P.a₀ (fibreSite P.a₀ x)) *
            Real.sqrt (fibreCard P.a₀ (fibreSite P.a₀ y))) := by
    have a1 := hh.ne'
    have a3 := (Real.sqrt_pos.2 (ypos x)).ne'
    have a4 := (Real.sqrt_pos.2 (ypos y)).ne'
    have a5 := (Real.sqrt_pos.2 (hN x)).ne'
    have a6 := (Real.sqrt_pos.2 (hN y)).ne'
    have a7 := hu0.ne'
    rw [hθ, hβd]
    simp only
    field_simp
  have id : (P.dat.C - liftJ P.a₀ P.dat'.C) x y =
      ((β * Real.sqrt (P.dat.y x) * Real.sqrt (P.dat.y y) : ℝ) : ℂ) *
        (P.err x y + ((1 - θ x * θ y : ℝ) : ℂ) *
          P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ y)) := by
    have k := congrArg (fun t : ℝ => (t : ℂ)) key
    rw [Matrix.sub_apply]
    unfold liftJ RespData.C LiftData.err
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, hb, hb', ← hβd]
    push_cast at k ⊢
    linear_combination (P.dat'.G (fibreSite P.a₀ x) (fibreSite P.a₀ y)) * k
  have pre : 0 ≤ β * Real.sqrt (P.dat.y x) * Real.sqrt (P.dat.y y) :=
    mul_nonneg (mul_nonneg β0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [id, norm_mul, Complex.norm_of_nonneg pre, ← hβd]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) pre
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right τ (norm_nonneg _)

/-- A sum over the fine sites of a function of the image is paid by the primed sum, since
`h²N_a ≤ (1 + η)(h')²`, before (23.3) [eq:G42]. -/
private lemma highLift_fibre {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η : ℝ}
    {a₀ : ZMod l → ZMod l'} (hm : LiftMap h h' η a₀) {F : Site l' → ℝ} (hF : ∀ b, 0 ≤ F b) :
    h ^ 2 * ∑ z : Site l, F (fibreSite a₀ z) ≤ (1 + η) * h' ^ 2 * ∑ b, F b := by
  have e : ∑ z : Site l, F (fibreSite a₀ z) = ∑ b, (fibreCard a₀ b : ℝ) * F b := by
    rw [← Finset.sum_fiberwise' Finset.univ (fibreSite a₀) F]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold fibreCard
    rfl
  rw [e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 := (abs_le.1 (hm.count b)).2
  have h2 := mul_le_mul_of_nonneg_right
    (show h ^ 2 * (fibreCard a₀ b : ℝ) ≤ (1 + η) * h' ^ 2 by linarith) (hF b)
  linarith

/-- The distances of the two states agree up to the tolerance of the map, after (23.15)
[eq:G54]. -/
private lemma highLift_dist {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) {b B D : ℝ} (hP : P.Ok c b B D) (hu : 1 ≤ P.u) (x y : Site l) :
    P.dat.rho x y ≤
      P.dat'.rho (fibreSite P.a₀ x) (fibreSite P.a₀ y) + P.η / P.u ^ 31 := by
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hm, hβ, hm', hβ', -, -⟩ := highLift_point hc hP hu
  rw [(highLift_state hu0 hP.grid.scale.mesh.1 hm hβ).2.2,
    (highLift_state hu0 hP.grid.scale'.mesh.1 hm' hβ').2.2, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hu0.le _)
  have := (abs_le.1 (hP.grid.map.dist x y)).1
  linarith

/-- The weighted columns of `C − JC'Jᵗ` at one point: the error `E` by (23.15) [eq:G54] with the
power four, and the change of the factors by the moments of the primed state. -/
private lemma highLift_col {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) {b B D D₇ D₈ : ℝ} (hP : P.Ok c b B D) (hu : 64 ≤ P.u) (hD₈ : 0 < D₈)
    (hD₇ : D₇ = 4 * D₈ + c.κ + 10) (hB : D₇ + 1 ≤ B) (k : ℕ)
    (hmom : P.MomIn' c (4 * k + 40))
    (hW : ∀ x, P.h ^ 2 * ∑ y, (1 + P.dat.rho x y) ^ (4 * k) * ‖P.err x y‖ ^ 4 ≤ P.u ^ (-D₇))
    (hM : ∀ x, 0 < P.chat x ∧ |P.dat.mass x - P.chat x| ≤ P.u ^ (-D₇) * P.chat x ∧
      c.ym / 4 ≤ P.dat.y x ∧ P.dat.y x ≤ 2 * c.Yp)
    (hG : ∀ x y, P.dat.G x y = P.dat.G y x) (hG' : ∀ a b, P.dat'.G a b = P.dat'.G b a)
    (y : Site l) :
    ∑ x, (1 + P.dat.rho x y) ^ (4 * k) * ‖(P.dat.C - liftJ P.a₀ P.dat'.C) x y‖ ^ 4 /
        (P.dat.mass x * P.dat.mass y ^ 2) ≤
      8 * (16 / c.ym ^ 2 + 12 ^ 4 * 4 * 4 ^ (4 * k) * (6 * c.Yp / c.ym) ^ 2) *
        P.u ^ (-(4 * D₈ + 1)) := by
  have y0 := hc.center.1
  have Y0 : 0 < c.Yp := y0.trans_le hc.center.2
  have κ1 := hc.power
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have pow0 : ∀ s : ℝ, 0 ≤ P.u ^ s := fun s => Real.rpow_nonneg hu0.le s
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  obtain ⟨hm, hβ, hm', hβ', -, hy'⟩ := highLift_point hc hP hu1
  obtain ⟨hs, -, hρ⟩ := highLift_state hu0 hh hm hβ
  obtain ⟨hs', hb', hρ'⟩ := highLift_state hu0 hh' hm' hβ'
  have D70 : 1 ≤ D₇ := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = P.u ^ (-D₇) := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ pow0 _
  have εu : ε ≤ P.u⁻¹ := by
    rw [hε, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have ε64 : ε ≤ 1 / 64 := by
    rw [one_div]
    exact εu.trans (inv_anti₀ (by norm_num) hu)
  have hη : P.η ≤ ε := by
    refine hP.grid.tol.trans ?_
    have h1 : P.u ^ (-B) ≤ P.u ^ (-D₇ + -1) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_add hu0, Real.rpow_neg_one, ← hε] at h1
    have h2 : P.u⁻¹ ≤ 8⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 ε0
    linarith
  have η0 : 0 ≤ P.η := (abs_nonneg _).trans (hP.grid.map.dist y y)
  have ypos : ∀ x, 0 < P.dat.y x := fun x => lt_of_lt_of_le (by linarith) (hM x).2.2.1
  have ypos' : ∀ a, 0 < P.dat'.y a := fun a => lt_of_lt_of_le (by linarith) (hy' a).1
  have ρ0 : ∀ x z, 0 ≤ P.dat.rho x z := fun x z => by
    rw [hρ]
    exact div_nonneg (mul_nonneg hh.le (Nat.cast_nonneg _)) (pow_nonneg hu0.le _)
  have ρ0' : ∀ x z, 0 ≤ P.dat'.rho x z := fun x z => by
    rw [hρ']
    exact div_nonneg (mul_nonneg hh'.le (Nat.cast_nonneg _)) (pow_nonneg hu0.le _)
  have ρsym : ∀ x z, P.dat.rho x z = P.dat.rho z x := fun x z => by
    have h : ∀ a b : Site l, torusDist a b = torusDist b a := fun a b => by
      unfold torusDist cyclicDist
      rw [min_comm (a.1 - b.1).val, min_comm (a.2 - b.2).val]
    rw [hρ, hρ, h]
  have ρsym' : ∀ x z, P.dat'.rho x z = P.dat'.rho z x := fun x z => by
    have h : ∀ a b : Site l', torusDist a b = torusDist b a := fun a b => by
      unfold torusDist cyclicDist
      rw [min_comm (a.1 - b.1).val, min_comm (a.2 - b.2).val]
    rw [hρ', hρ', h]
  have esym : ∀ x z, P.err x z = P.err z x := fun x z => by
    unfold LiftData.err
    rw [hG, hG']
  obtain ⟨a, ha⟩ : ∃ a, a = fibreSite P.a₀ y := ⟨_, rfl⟩
  -- the error term
  obtain ⟨E, hE⟩ : ∃ E : Site l → ℝ, E = fun x => (1 + P.dat.rho x y) ^ (4 * k) * ‖P.err x y‖ ^ 4 :=
    ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Site l → ℝ, F = fun x =>
      (1 + P.dat.rho x y) ^ (4 * k) * ‖P.dat'.G (fibreSite P.a₀ x) a‖ ^ 4 := ⟨_, rfl⟩
  have sumE : P.h ^ 2 * ∑ x, E x ≤ ε := by
    rw [hε, hE]
    refine le_trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))) (hW y)
    rw [ρsym, esym]
  -- the primed moments
  have J0 : P.dat'.J 0 ≤ P.u ^ c.κ := hmom.1.1
  have J2k : P.dat'.J (2 * k) ≤ P.u ^ c.κ :=
    highLift_interp P.dat' (by rw [hs']; exact div_nonneg (sq_nonneg _) (pow_nonneg hu0.le _))
      hmom.1.1 hmom.1.2 (by omega)
  have b0' : 0 < P.dat'.β := by
    rw [hb']
    exact div_pos (pow_pos hh' 2) (pow_pos hu0 _)
  have m0' : 0 < P.dat'.m := hm'.symm ▸ hu0
  have row : ∀ n : ℕ, P.dat'.J n ≤ P.u ^ c.κ →
      P.h' ^ 2 * ∑ z, P.dat'.rho a z ^ (2 * n) * ‖P.dat'.G a z‖ ^ 4 ≤
        P.u ^ c.κ * (P.u ^ 60 * P.dat'.y a ^ 2) := fun n hn => by
    have h1 := (highLift_row P.dat' m0' b0' ypos' n a).trans hn
    have q : 0 < P.u ^ 60 * P.dat'.y a ^ 2 := mul_pos (pow_pos hu0 _) (pow_pos (ypos' a) 2)
    have e : P.dat'.h * P.dat'.m ^ 2 / P.dat'.y a ^ 2 =
        P.h' ^ 2 / (P.u ^ 60 * P.dat'.y a ^ 2) := by
      have a1 := hu0.ne'
      have a2 := (ypos' a).ne'
      rw [hs', hm']
      field_simp
    rw [e, div_mul_eq_mul_div, div_le_iff₀ q] at h1
    exact h1
  obtain ⟨G4, hG4⟩ : ∃ G4 : Site l' → ℝ, G4 = fun z =>
      (1 + P.dat'.rho a z ^ (4 * k)) * ‖P.dat'.G a z‖ ^ 4 := ⟨_, rfl⟩
  have G40 : ∀ z, 0 ≤ G4 z := fun z => by
    rw [hG4]
    exact mul_nonneg (add_nonneg zero_le_one (pow_nonneg (ρ0' _ _) _))
      (pow_nonneg (norm_nonneg _) _)
  have sumG : P.h' ^ 2 * ∑ z, G4 z ≤ 2 * (P.u ^ c.κ * (P.u ^ 60 * P.dat'.y a ^ 2)) := by
    have h1 := row 0 J0
    have h2 := row (2 * k) J2k
    have e : ∑ z, G4 z = (∑ z, P.dat'.rho a z ^ (2 * 0) * ‖P.dat'.G a z‖ ^ 4) +
        ∑ z, P.dat'.rho a z ^ (2 * (2 * k)) * ‖P.dat'.G a z‖ ^ 4 := by
      rw [← Finset.sum_add_distrib, hG4]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [show 2 * (2 * k) = 4 * k by ring, mul_zero, pow_zero]
      ring
    rw [e, mul_add]
    exact (add_le_add h1 h2).trans_eq (two_mul _).symm
  have Fle : ∀ x, F x ≤ 4 ^ (4 * k) * G4 (fibreSite P.a₀ x) := fun x => by
    have d1 := highLift_dist hc hP hu1 x y
    rw [← ha] at d1
    have d2 : P.η / P.u ^ 31 ≤ 1 := by
      rw [div_le_one (pow_pos hu0 _)]
      exact hη.trans (ε64.trans (le_trans (by norm_num) (one_le_pow₀ hu1)))
    have r0 := ρ0' a (fibreSite P.a₀ x)
    have h1 : 1 + P.dat.rho x y ≤ 2 * (1 + P.dat'.rho a (fibreSite P.a₀ x)) := by
      rw [ρsym' a]
      rw [ρsym' a] at r0
      linarith
    have h2 : (1 + P.dat'.rho a (fibreSite P.a₀ x)) ^ (4 * k) ≤
        2 ^ (4 * k) * (1 + P.dat'.rho a (fibreSite P.a₀ x) ^ (4 * k)) := by
      have m : 1 + P.dat'.rho a (fibreSite P.a₀ x) ≤
          2 * max 1 (P.dat'.rho a (fibreSite P.a₀ x)) := by
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
      refine (pow_le_pow_left₀ (by linarith) m _).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _)
      rcases max_cases 1 (P.dat'.rho a (fibreSite P.a₀ x)) with h | h <;> rw [h.1]
      · rw [one_pow]
        exact le_add_of_nonneg_right (pow_nonneg r0 _)
      · exact le_add_of_nonneg_left zero_le_one
    have h3 : (1 + P.dat.rho x y) ^ (4 * k) ≤
        4 ^ (4 * k) * (1 + P.dat'.rho a (fibreSite P.a₀ x) ^ (4 * k)) := by
      refine (pow_le_pow_left₀ (by linarith [ρ0 x y]) h1 _).trans ?_
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg zero_le_two _)).trans_eq ?_
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [hF, hG4]
    simp only
    rw [hG' (fibreSite P.a₀ x) a, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg _) _)
  have sumF : P.h ^ 2 * ∑ x, F x ≤
      4 ^ (4 * k) * (4 * (P.u ^ c.κ * (P.u ^ 60 * P.dat'.y a ^ 2))) := by
    have h1 := highLift_fibre hP.grid.map G40
    have h2 : (1 + P.η) * P.h' ^ 2 * ∑ z, G4 z ≤
        4 * (P.u ^ c.κ * (P.u ^ 60 * P.dat'.y a ^ 2)) := by
      have s0 : 0 ≤ P.h' ^ 2 * ∑ z, G4 z :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun z _ => G40 z)
      have η1 : 1 + P.η ≤ 2 := by linarith
      rw [mul_assoc]
      refine (mul_le_mul η1 sumG s0 zero_le_two).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Fle x) (sq_nonneg _)).trans ?_
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg (by norm_num) _)
  -- the two terms of one entry
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 12 * ε := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by
    rw [hτ]
    exact mul_nonneg (by norm_num) ε0
  obtain ⟨K, hK⟩ : ∃ K, K = 8 * P.h ^ 2 / (P.u ^ 58 * P.dat.y y ^ 2) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := hK ▸ div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (pow_nonneg hu0.le _) (sq_nonneg _))
  have term : ∀ x, (1 + P.dat.rho x y) ^ (4 * k) * ‖(P.dat.C - liftJ P.a₀ P.dat'.C) x y‖ ^ 4 /
      (P.dat.mass x * P.dat.mass y ^ 2) ≤ K * (E x + τ ^ 4 * F x) := fun x => by
    have d1 := highLift_diff hc hP hu1 ε64 hη (by rw [hε]; exact hM) x y
    rw [← hτ, ← ha] at d1
    obtain ⟨e, he⟩ : ∃ e, e = ‖P.err x y‖ := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = ‖P.dat'.G (fibreSite P.a₀ x) a‖ := ⟨_, rfl⟩
    have e0 : 0 ≤ e := he ▸ norm_nonneg _
    have g0 : 0 ≤ g := hg ▸ norm_nonneg _
    rw [← he, ← hg] at d1
    have h4 := pow_le_pow_left₀ (norm_nonneg _) d1 4
    have h8 : (e + τ * g) ^ 4 ≤ 8 * (e ^ 4 + τ ^ 4 * g ^ 4) := by
      have := add_pow_le e0 (mul_nonneg τ0 g0) 4
      rw [mul_pow] at this
      exact this.trans_eq (by norm_num)
    have sx : Real.sqrt (P.dat.y x) ^ 4 = P.dat.y x ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (ypos x).le]
    have sy : Real.sqrt (P.dat.y y) ^ 4 = P.dat.y y ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (ypos y).le]
    have h5 : ‖(P.dat.C - liftJ P.a₀ P.dat'.C) x y‖ ^ 4 ≤
        (P.h ^ 2 / P.u ^ 61) ^ 4 * P.dat.y x ^ 2 * P.dat.y y ^ 2 *
          (8 * (e ^ 4 + τ ^ 4 * g ^ 4)) := by
      refine h4.trans ?_
      rw [mul_pow, mul_pow, mul_pow, sx, sy]
      exact mul_le_mul_of_nonneg_left h8 (mul_nonneg (mul_nonneg
        (pow_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg hu0.le _)) _) (sq_nonneg _))
        (sq_nonneg _))
    have mx : P.dat.mass x = P.h ^ 2 / P.u ^ 62 * P.dat.y x ^ 2 := by
      unfold RespData.mass
      rw [hs]
    have my : P.dat.mass y = P.h ^ 2 / P.u ^ 62 * P.dat.y y ^ 2 := by
      unfold RespData.mass
      rw [hs]
    have mpos : 0 < P.dat.mass x * P.dat.mass y ^ 2 := by
      rw [mx, my]
      have p : 0 < P.h ^ 2 / P.u ^ 62 := div_pos (pow_pos hh 2) (pow_pos hu0 _)
      exact mul_pos (mul_pos p (pow_pos (ypos x) 2))
        (pow_pos (mul_pos p (pow_pos (ypos y) 2)) 2)
    have w0 : 0 ≤ (1 + P.dat.rho x y) ^ (4 * k) := pow_nonneg (by linarith [ρ0 x y]) _
    rw [div_le_iff₀ mpos]
    refine (mul_le_mul_of_nonneg_left h5 w0).trans_eq ?_
    rw [hE, hF]
    simp only
    rw [← he, ← hg, hK, mx, my]
    have a1 := hh.ne'
    have a2 := hu0.ne'
    have a3 := (ypos x).ne'
    have a4 := (ypos y).ne'
    field_simp
  refine (Finset.sum_le_sum fun x _ => term x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the sum of the column
  have split : K * ((∑ x, E x) + τ ^ 4 * ∑ x, F x) =
      8 / (P.u ^ 58 * P.dat.y y ^ 2) *
        ((P.h ^ 2 * ∑ x, E x) + τ ^ 4 * (P.h ^ 2 * ∑ x, F x)) := by
    rw [hK]
    ring
  have c0 : 0 ≤ 8 / (P.u ^ 58 * P.dat.y y ^ 2) :=
    div_nonneg (by norm_num) (mul_nonneg (pow_nonneg hu0.le _) (sq_nonneg _))
  rw [split]
  refine (mul_le_mul_of_nonneg_left (add_le_add sumE
    (mul_le_mul_of_nonneg_left sumF (pow_nonneg τ0 4))) c0).trans ?_
  have yy : (P.dat.y y ^ 2)⁻¹ ≤ 16 / c.ym ^ 2 := by
    have h1 := pow_le_pow_left₀ (by linarith) (hM y).2.2.1 2
    have h2 := inv_anti₀ (pow_pos (by linarith) 2) h1
    refine h2.trans_eq ?_
    rw [div_pow, inv_div]
    norm_num
  have ratio : P.dat'.y a ^ 2 * (P.dat.y y ^ 2)⁻¹ ≤ (6 * c.Yp / c.ym) ^ 2 := by
    have h1 := pow_le_pow_left₀ (ypos' a).le (hy' a).2 2
    refine (mul_le_mul h1 yy (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
    ring
  have ex : 8 / (P.u ^ 58 * P.dat.y y ^ 2) *
      (ε + τ ^ 4 * (4 ^ (4 * k) * (4 * (P.u ^ c.κ * (P.u ^ 60 * P.dat'.y a ^ 2))))) =
      8 * ((P.dat.y y ^ 2)⁻¹ * (ε / P.u ^ 58) +
        12 ^ 4 * 4 * 4 ^ (4 * k) * (P.dat'.y a ^ 2 * (P.dat.y y ^ 2)⁻¹) *
          (ε ^ 4 * P.u ^ c.κ * P.u ^ 2)) := by
    have a2 := hu0.ne'
    have a4 := (ypos y).ne'
    rw [hτ]
    field_simp
  rw [ex]
  have t1 : ε / P.u ^ 58 ≤ P.u ^ (-(4 * D₈ + 1)) := by
    rw [hε, ← Real.rpow_natCast P.u 58, ← Real.rpow_sub hu0]
    refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
    push_cast
    linarith
  have t2 : ε ^ 4 * P.u ^ c.κ * P.u ^ 2 ≤ P.u ^ (-(4 * D₈ + 1)) := by
    rw [hε, ← Real.rpow_mul_natCast hu0.le, ← Real.rpow_natCast P.u 2, ← Real.rpow_add hu0,
      ← Real.rpow_add hu0]
    refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
    push_cast
    linarith
  have s1 : (P.dat.y y ^ 2)⁻¹ * (ε / P.u ^ 58) ≤
      16 / c.ym ^ 2 * P.u ^ (-(4 * D₈ + 1)) :=
    mul_le_mul yy t1 (div_nonneg ε0 (pow_nonneg hu0.le _))
      (div_nonneg (by norm_num) (sq_nonneg _))
  have s2 : 12 ^ 4 * 4 * 4 ^ (4 * k) * (P.dat'.y a ^ 2 * (P.dat.y y ^ 2)⁻¹) *
      (ε ^ 4 * P.u ^ c.κ * P.u ^ 2) ≤
      12 ^ 4 * 4 * 4 ^ (4 * k) * (6 * c.Yp / c.ym) ^ 2 * P.u ^ (-(4 * D₈ + 1)) := by
    have c1 : (0 : ℝ) ≤ 12 ^ 4 * 4 * 4 ^ (4 * k) :=
      mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ratio c1) t2
      (mul_nonneg (mul_nonneg (pow_nonneg ε0 _) (pow0 _)) (sq_nonneg _))
      (mul_nonneg c1 (sq_nonneg _))
  linear_combination 8 * s1 + 8 * s2

/-! ### One cell -/

/-- The preimage of an interval of a comparable partition has scaled length at most `h'κ₊ℓ + h`,
§23.3 [sub:warm-lift-3]. -/
private lemma highLift_arc {l l' : ℕ} [NeZero l] [NeZero l'] {h h' η : ℝ}
    {a₀ : ZMod l → ZMod l'} (hm : LiftMap h h' η a₀) {k : ℕ} {cz : ZMod l' → Fin k}
    {κm κp ℓ : ℝ} (hcz : ArcComparable cz κm κp ℓ) (i : Fin k) :
    h * ((Finset.univ.filter fun s => cz (a₀ s) = i).card : ℝ) ≤ h' * (κp * ℓ) + h := by
  obtain ⟨a, len, -, hlen, hiff, -, hκ⟩ := hcz i
  have e : (Finset.univ.filter fun s => cz (a₀ s) = i) =
      Finset.univ.filter fun s => (a₀ s - a).val < len :=
    Finset.filter_congr fun s _ => hiff (a₀ s)
  rw [e]
  have h1 := (abs_le.1 (hm.arc a len hlen)).2
  have h2 := mul_le_mul_of_nonneg_left hκ (hm.mesh.1.le.trans hm.mesh.2.1)
  linarith

/-- The sites of a cell. -/
private lemma highLift_mem {l : ℕ} [NeZero l] (G : CellGrid l) (I : Fin G.k₁ × Fin G.k₂)
    (z : Site l) : z ∈ cellSet G I ↔ G.cell z = I := by
  unfold cellSet
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- The mass of a lifted cell is at most a constant: `c(I) ≍ 1` in §23.3 [sub:warm-lift-3]. -/
private lemma highLift_cell {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    (hc : c.Ok) {b B D : ℝ} (hP : P.Ok c b B D) (hu : 1 ≤ P.u)
    (hy : ∀ x, 0 ≤ P.dat.y x ∧ P.dat.y x ≤ 2 * c.Yp) {κm κp : ℝ} (hκ : 0 ≤ κp)
    {part' : CellGrid l'} (hcomp : part'.Comparable κm κp (ellOf P.dat'))
    (I : Fin part'.k₁ × Fin part'.k₂) :
    ∑ y ∈ cellSet (liftCells P.a₀ part') I, P.dat.mass y ≤ (2 * c.Yp) ^ 2 * (κp + 1) ^ 2 := by
  have hu0 : 0 < P.u := by linarith
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  have hh1 := hP.grid.map.mesh.2.1.trans hP.grid.map.mesh.2.2
  obtain ⟨hm, hβ, hm', hβ', -, -⟩ := highLift_point hc hP hu
  obtain ⟨hs, -, -⟩ := highLift_state hu0 hh hm hβ
  obtain ⟨hs', -, -⟩ := highLift_state hu0 hh' hm' hβ'
  have u31 : (1 : ℝ) ≤ P.u ^ 31 := one_le_pow₀ hu
  have ell : P.h' * ellOf P.dat' = P.u ^ 31 := by
    unfold ellOf
    have e : P.h' ^ 2 / P.u ^ 62 = (P.h' / P.u ^ 31) ^ 2 := by
      rw [div_pow, ← pow_mul]
    rw [hs', e, Real.sqrt_sq (div_nonneg hh'.le (pow_nonneg hu0.le _))]
    have a1 := hh'.ne'
    field_simp
  have side : ∀ n : ℕ, P.h * (n : ℝ) ≤ P.h' * (κp * ellOf P.dat') + P.h →
      P.h * (n : ℝ) ≤ (κp + 1) * P.u ^ 31 := fun n hn => by
    refine hn.trans ?_
    rw [mul_left_comm, ell]
    linarith
  have h1 := side _ (highLift_arc hP.grid.map hcomp.1 I.1)
  have h2 := side _ (highLift_arc hP.grid.map hcomp.2 I.2)
  obtain ⟨n₁, e1⟩ : ∃ n, n = (Finset.univ.filter fun s => part'.cx (P.a₀ s) = I.1).card :=
    ⟨_, rfl⟩
  obtain ⟨n₂, e2⟩ : ∃ n, n = (Finset.univ.filter fun s => part'.cy (P.a₀ s) = I.2).card :=
    ⟨_, rfl⟩
  rw [← e1] at h1
  rw [← e2] at h2
  have card : (cellSet (liftCells P.a₀ part') I).card = n₁ * n₂ := by
    have e : cellSet (liftCells P.a₀ part') I =
        (Finset.univ.filter fun s => part'.cx (P.a₀ s) = I.1) ×ˢ
          (Finset.univ.filter fun s => part'.cy (P.a₀ s) = I.2) := by
      ext x
      simp [cellSet, liftCells, CellGrid.cell, Prod.ext_iff]
    rw [e, Finset.card_product, e1, e2]
  have mass : ∀ y, P.dat.mass y ≤ P.h ^ 2 / P.u ^ 62 * (2 * c.Yp) ^ 2 := fun y => by
    unfold RespData.mass
    rw [hs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy y).1 (hy y).2 2)
      (div_nonneg (sq_nonneg _) (pow_nonneg hu0.le _))
  refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => mass y).trans ?_
  rw [card, nsmul_eq_mul]
  have q : 0 ≤ (κp + 1) * P.u ^ 31 := mul_nonneg (by linarith) (pow_nonneg hu0.le _)
  have h3 := mul_le_mul h1 h2 (mul_nonneg hh.le (Nat.cast_nonneg _)) q
  have e : ((n₁ * n₂ : ℕ) : ℝ) * (P.h ^ 2 / P.u ^ 62 * (2 * c.Yp) ^ 2) =
      (P.h * n₁ * (P.h * n₂)) * ((2 * c.Yp) ^ 2 / P.u ^ 62) := by
    push_cast
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_right h3
    (div_nonneg (sq_nonneg _) (pow_nonneg hu0.le _))).trans_eq ?_
  have a1 := hu0.ne'
  field_simp

/-! ### The error and the high data -/

/-- The error of the mixed tests on inputs supported on one diffusion cell, §23.3
[sub:warm-lift-3]: by Hölder in the weighted density, (23.15) [eq:G54] with `j = 4` and `c(I) ≍ 1`,
with no factor of the full side; both orientations. -/
theorem high_error (c : LiftPar) (hc : c.Ok) (κm κp D₈ : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp)
    (hD : 0 < D₈) : LiftFor c fun k l l' _ _ P => ∀ part' : CellGrid l',
      part'.Comparable κm κp (ellOf P.dat') → P.MomIn' c (4 * k + 40) →
      ∀ S ∈ ({(P.dat.C, P.dat'.C), (P.dat.Cᴴ, P.dat'.Cᴴ)} :
          Set (Matrix (Site l) (Site l) ℂ × Matrix (Site l') (Site l') ℂ)),
        ∀ (I : Fin part'.k₁ × Fin part'.k₂) (v : Site l → ℂ),
          wNorm 4 P.dat.mass (fun x =>
              ((1 + rhoSet P.dat (cellSet (liftCells P.a₀ part') I) x) ^ k : ℝ) *
              ((S.1 - liftJ P.a₀ S.2) *ᵥ restrictTo (cellSet (liftCells P.a₀ part') I) v) x) ≤
            P.u ^ (-D₈) * wNorm (4 / 3) P.dat.mass
              (restrictTo (cellSet (liftCells P.a₀ part') I) v) := by
  have y0 := hc.center.1
  have κ1 := hc.power
  have Y0 : 0 < c.Yp := y0.trans_le hc.center.2
  have κp0 : 0 ≤ κp := by linarith
  obtain ⟨D₇, hD₇⟩ : ∃ D₇, D₇ = 4 * D₈ + c.κ + 10 := ⟨_, rfl⟩
  have D70 : 0 < D₇ := by linarith
  refine highLift_imp (liftFor_and (highLift_reindex (lift_weighted c hc D₇ D70) (4 * ·))
    (lift_mass c hc D₇ D70)) (D₇ + 1) fun k => ?_
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = 8 * (16 / c.ym ^ 2 + 12 ^ 4 * 4 * 4 ^ (4 * k) * (6 * c.Yp / c.ym) ^ 2) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    rw [hA]
    positivity
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = (2 * c.Yp) ^ 2 * (κp + 1) ^ 2 := ⟨_, rfl⟩
  refine ⟨max 64 (M * A), fun l l' _ _ P b B D hB hu hP hS part' hcomp hmom S hS' I v => ?_⟩
  obtain ⟨hW, hM⟩ := hS
  have hu64 : 64 ≤ P.u := (le_max_left _ _).trans hu
  have huA : M * A ≤ P.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  obtain ⟨hm, hβ, hm', hβ', hG'pen, -⟩ := highLift_point hc hP hu1
  obtain ⟨hs, -, hρ⟩ := highLift_state hu0 hh hm hβ
  obtain ⟨hs', -, -⟩ := highLift_state hu0 hh' hm' hβ'
  have hbase' := (point_host hc hu1 hP.grid hP.host).1
  obtain ⟨hG, hG'⟩ := highLift_sym hP.host hbase' hG'pen
  have mom21 : P.MomIn' c (4 * k + 21) := highLift_mom hmom (by omega)
    (by rw [hs']; exact div_nonneg (sq_nonneg _) (pow_nonneg hu0.le _))
  have hW4 := fun x => hW mom21 4 (by simp) x
  have ypos : ∀ x, 0 < P.dat.y x := fun x => lt_of_lt_of_le (by linarith) (hM x).2.2.1
  have mpos : ∀ x, 0 < P.dat.mass x := fun x => by
    unfold RespData.mass
    rw [hs]
    exact mul_pos (div_pos (pow_pos hh 2) (pow_pos hu0 _)) (pow_pos (ypos x) 2)
  have ρ0 : ∀ x z, 0 ≤ P.dat.rho x z := fun x z => by
    rw [hρ]
    exact div_nonneg (mul_nonneg hh.le (Nat.cast_nonneg _)) (pow_nonneg hu0.le _)
  obtain ⟨U, hU⟩ : ∃ U, U = cellSet (liftCells P.a₀ part') I := ⟨_, rfl⟩
  rw [← hU]
  have set0 : ∀ x, 0 ≤ rhoSet P.dat U x := fun x => by
    unfold rhoSet
    split_ifs with h
    · exact Finset.le_inf' h _ fun z _ => ρ0 x z
    · exact le_rfl
  have set1 : ∀ x, ∀ y ∈ U, rhoSet P.dat U x ≤ P.dat.rho x y := fun x y hy => by
    unfold rhoSet
    rw [dite_eq_left_of_eq_true (eq_true ⟨y, hy⟩)]
    exact Finset.inf'_le _ hy
  have Q0 : 0 ≤ A * P.u ^ (-(4 * D₈ + 1)) := mul_nonneg A0 (Real.rpow_nonneg hu0.le _)
  refine highLift_holder (M := M) (Q := A * P.u ^ (-(4 * D₈ + 1))) mpos
    (fun x => pow_nonneg (by linarith [set0 x]) _) _ U v Q0 (Real.rpow_nonneg hu0.le _) ?_
    (fun y hy => ?_) ?_
  · rw [hU, hMd]
    exact highLift_cell hc hP hu1 (fun x => ⟨(ypos x).le, (hM x).2.2.2⟩) κp0 hcomp I
  · have col := highLift_col hc hP hu64 hD hD₇ hB k hmom hW4 hM hG hG' y
    rw [← hA] at col
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) col
    refine div_le_div_of_nonneg_right ?_
      (mul_nonneg (mpos x).le (sq_nonneg _))
    rw [highLift_orient hG hG' S hS' x y, ← pow_mul, mul_comm k 4]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [set0 x]) ?_ _)
      (pow_nonneg (norm_nonneg _) _)
    exact add_le_add le_rfl (set1 x y hy)
  · have e : (P.u ^ (-D₈)) ^ 4 = P.u ^ (-(4 * D₈)) := by
      rw [← Real.rpow_mul_natCast hu0.le]
      refine congrArg (fun s : ℝ => P.u ^ s) ?_
      push_cast
      ring
    have e2 : P.u ^ (-(4 * D₈)) = P.u * P.u ^ (-(4 * D₈ + 1)) := by
      conv_rhs => arg 1; rw [← Real.rpow_one P.u]
      rw [← Real.rpow_add hu0]
      refine congrArg (fun s : ℝ => P.u ^ s) ?_
      ring
    rw [e, e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right huA (Real.rpow_nonneg hu0.le _)

/-- The high data (15.1) [eq:F35] on the physical grid at every order `k` chosen after `b, B`, §23.4
[sub:warm-lift-4], with the constant `C_k` up to `1/u`. -/
theorem lift_highData (c : LiftPar) (hc : c.Ok) (κm κp : ℝ) (hκ : 0 < κm) (hκp : κm ≤ κp) :
    LiftFor c fun k l l' _ _ P => ∀ (part' : CellGrid l') (Ck : ℝ),
      part'.Comparable κm κp (ellOf P.dat') → P.MomIn' c (4 * k + 40) → 0 ≤ Ck →
      EntranceHigh P.dat' k Ck part' →
        EntranceHigh P.dat k ((1 + 1 / P.u) * Ck + 1 / P.u) (liftCells P.a₀ part') := by
  have y0 := hc.center.1
  refine highLift_imp (liftFor_and (high_error c hc κm κp 2 hκ hκp two_pos)
    (liftFor_and (highLift_reindex (lift_moment c hc) (2 * ·)) (lift_mass c hc 2 two_pos))) 1
    fun k => ?_
  refine ⟨max 16 (64 * k), fun l l' _ _ P b B D hB hu hP hS part' Ck hcomp hmom hCk hE => ?_⟩
  obtain ⟨herr, hJ, hM⟩ := hS
  have hu16 : 16 ≤ P.u := (le_max_left _ _).trans hu
  have huk : 64 * (k : ℝ) ≤ P.u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have hh := hP.grid.scale.mesh.1
  have hh' := hP.grid.scale'.mesh.1
  obtain ⟨hm, hβ, hm', hβ', -, hy'⟩ := highLift_point hc hP hu1
  obtain ⟨hs, -, hρ⟩ := highLift_state hu0 hh hm hβ
  obtain ⟨hs', -, hρ'⟩ := highLift_state hu0 hh' hm' hβ'
  have mom21 : P.MomIn' c (2 * k + 21) := highLift_mom hmom (by omega)
    (by rw [hs']; exact div_nonneg (sq_nonneg _) (pow_nonneg hu0.le _))
  have w0 : 0 ≤ 1 + 1 / P.u := add_nonneg zero_le_one (div_nonneg zero_le_one hu0.le)
  refine ⟨(hJ mom21).trans (add_le_add (mul_le_mul_of_nonneg_left hE.1 w0) le_rfl),
    fun S hSS (I : Fin part'.k₁ × Fin part'.k₂) x => ?_⟩
  -- the pair of the orientation
  obtain ⟨S', hpair, hS'⟩ : ∃ S' : Matrix (Site l') (Site l') ℂ,
      (S, S') ∈ ({(P.dat.C, P.dat'.C), (P.dat.Cᴴ, P.dat'.Cᴴ)} :
          Set (Matrix (Site l) (Site l) ℂ × Matrix (Site l') (Site l') ℂ)) ∧
        S' ∈ ({P.dat'.C, P.dat'.Cᴴ} : Set (Matrix (Site l') (Site l') ℂ)) := by
    rcases hSS with rfl | hS2
    · exact ⟨P.dat'.C, Set.mem_insert _ _, Set.mem_insert _ _⟩
    · rw [Set.mem_singleton_iff] at hS2
      subst hS2
      exact ⟨P.dat'.Cᴴ, Set.mem_insert_of_mem _ rfl, Set.mem_insert_of_mem _ rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset (Site l), U = cellSet (liftCells P.a₀ part') I := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U' : Finset (Site l'), U' = cellSet (l := l') part' I := ⟨_, rfl⟩
  have err := herr part' hcomp hmom (S, S') hpair I x
  simp only at err
  rw [← hU] at err ⊢
  have mem : ∀ z, z ∈ U ↔ fibreSite P.a₀ z ∈ U' := fun z => by
    have e : (liftCells P.a₀ part').cell z = part'.cell (fibreSite P.a₀ z) := by
      simp only [CellGrid.cell, liftCells, fibreSite]
    rw [hU, hU']
    refine (highLift_mem (liftCells P.a₀ part') I z).trans
      (Iff.trans ?_ (highLift_mem part' I (fibreSite P.a₀ z)).symm)
    exact Iff.of_eq (congrArg (fun t : Fin part'.k₁ × Fin part'.k₂ => t = I) e)
  obtain ⟨g, hg⟩ : ∃ g, g = restrictTo U x := ⟨_, rfl⟩
  rw [← hg] at err ⊢
  have gU : ∀ z, fibreSite P.a₀ z ∉ U' → g z = 0 := fun z hz => by
    rw [hg]
    unfold restrictTo
    exact ite_eq_right fun h => hz ((mem z).1 h)
  -- the masses
  have ypos : ∀ x, 0 < P.dat.y x := fun x => lt_of_lt_of_le (by linarith) (hM x).2.2.1
  have mpos : ∀ x, 0 < P.dat.mass x := fun x => by
    unfold RespData.mass
    rw [hs]
    exact mul_pos (div_pos (pow_pos hh 2) (pow_pos hu0 _)) (pow_pos (ypos x) 2)
  have mpos' : ∀ a, 0 < P.dat'.mass a := fun a => by
    unfold RespData.mass
    rw [hs']
    exact mul_pos (div_pos (pow_pos hh' 2) (pow_pos hu0 _))
      (pow_pos (lt_of_lt_of_le (by linarith) (hy' a).1) 2)
  have cpos : ∀ x, 0 < P.chat x := fun x => (hM x).1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = P.u ^ (-2 : ℝ) := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ Real.rpow_nonneg hu0.le _
  have εe : ε = (P.u ^ 2)⁻¹ := by
    rw [hε, Real.rpow_neg hu0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have εu : ε * P.u ≤ 1 / 16 := by
    have e : ε * P.u = P.u⁻¹ := by
      have a1 := hu0.ne'
      rw [εe]
      field_simp
    rw [e, one_div]
    exact inv_anti₀ (by norm_num) hu16
  have ε4 : ε ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hu1 ε0
    linarith
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + 2 * ε := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by linarith
  have cmp : ∀ x, P.chat x ≤ K * P.dat.mass x := fun x => by
    have h1 := (abs_le.1 (hM x).2.1).1
    rw [← hε] at h1
    have h2 : (1 - ε) * P.chat x ≤ P.dat.mass x := by linarith
    have h3 : 1 ≤ K * (1 - ε) := by
      have := mul_le_mul_of_nonneg_left (show ε ≤ 1 / 2 by linarith) ε0
      rw [hK]
      linarith
    refine (le_mul_of_one_le_left (cpos x).le h3).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  -- the rounding of the distances
  have η8 : P.η ≤ 8 := by
    refine hP.grid.tol.trans ?_
    have := Real.rpow_le_one_of_one_le_of_nonpos hu1 (show -B ≤ 0 by linarith)
    linarith
  have η0 : 0 ≤ P.η := by
    obtain ⟨z⟩ : Nonempty (Site l) := inferInstance
    exact (abs_nonneg _).trans (hP.grid.map.dist z z)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = P.η / P.u ^ 31 := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := hδ ▸ div_nonneg η0 (pow_nonneg hu0.le _)
  have fk : (1 + δ) ^ k ≤ 1 + 1 / (4 * P.u) := by
    have u30 : P.u ≤ P.u ^ 30 := le_self_pow₀ hu1 (by norm_num)
    have h1 : (k : ℝ) * δ * (8 * P.u) ≤ 1 := by
      have h2 : δ * P.u ^ 31 ≤ 8 := by
        rw [hδ, div_mul_cancel₀ _ (pow_pos hu0 31).ne']
        exact η8
      have h3 : 64 * (k : ℝ) * (δ * P.u) ≤ P.u ^ 30 * (δ * P.u) :=
        mul_le_mul_of_nonneg_right (huk.trans u30) (mul_nonneg δ0 hu0.le)
      have h4 : P.u ^ 30 * (δ * P.u) = δ * P.u ^ 31 := by ring
      linarith
    have h5 : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) δ0
    have h6 : (k : ℝ) * δ ≤ 1 / (8 * P.u) := by
      rw [le_div_iff₀ (by positivity)]
      exact h1
    have h7 : (k : ℝ) * δ ≤ 1 := h6.trans (by
      rw [div_le_one (by positivity)]
      linarith)
    have h8 : (1 + δ) ^ k ≤ Real.exp (k * δ) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) _
    have h9 := Real.abs_exp_sub_one_le (x := (k : ℝ) * δ) (by rwa [abs_of_nonneg h5])
    rw [abs_of_nonneg h5] at h9
    have h10 := (abs_le.1 h9).2
    have h11 : 2 * (1 / (8 * P.u)) = 1 / (4 * P.u) := by
      have a1 := hu0.ne'
      field_simp
      ring
    linarith
  -- the distances to the two cells
  have ρ0 : ∀ x z, 0 ≤ P.dat.rho x z := fun x z => by
    rw [hρ]
    exact div_nonneg (mul_nonneg hh.le (Nat.cast_nonneg _)) (pow_nonneg hu0.le _)
  have ρ0' : ∀ x z, 0 ≤ P.dat'.rho x z := fun x z => by
    rw [hρ']
    exact div_nonneg (mul_nonneg hh'.le (Nat.cast_nonneg _)) (pow_nonneg hu0.le _)
  have set0 : ∀ z, 0 ≤ rhoSet P.dat U z := fun z => by
    unfold rhoSet
    split_ifs with h
    · exact Finset.le_inf' h _ fun w _ => ρ0 z w
    · exact le_rfl
  have set0' : ∀ a, 0 ≤ rhoSet P.dat' U' a := fun a => by
    unfold rhoSet
    split_ifs with h
    · exact Finset.le_inf' h _ fun w _ => ρ0' a w
    · exact le_rfl
  have setle : ∀ z, rhoSet P.dat U z ≤ rhoSet P.dat' U' (fibreSite P.a₀ z) + δ := fun z => by
    by_cases h : U'.Nonempty
    · obtain ⟨w, hw, hmin⟩ := Finset.exists_mem_eq_inf' h (P.dat'.rho (fibreSite P.a₀ z))
      obtain ⟨s, hs1⟩ := hP.grid.map.onto w.1
      obtain ⟨t, ht1⟩ := hP.grid.map.onto w.2
      have hst : fibreSite P.a₀ (s, t) = w := Prod.ext hs1 ht1
      have hstU : (s, t) ∈ U := (mem _).2 (hst.symm ▸ hw)
      have e1 : rhoSet P.dat' U' (fibreSite P.a₀ z) = P.dat'.rho (fibreSite P.a₀ z) w := by
        unfold rhoSet
        rw [dite_eq_left_of_eq_true (eq_true h)]
        exact hmin
      have e2 : rhoSet P.dat U z ≤ P.dat.rho z (s, t) := by
        unfold rhoSet
        rw [dite_eq_left_of_eq_true (eq_true ⟨(s, t), hstU⟩)]
        exact Finset.inf'_le _ hstU
      have d := highLift_dist hc hP hu1 z (s, t)
      rw [hst, ← hδ] at d
      rw [e1]
      exact e2.trans d
    · have h' : ¬U.Nonempty := fun ⟨w, hw⟩ => h ⟨_, (mem w).1 hw⟩
      have e1 : rhoSet P.dat U z = 0 := by
        unfold rhoSet
        exact dite_eq_right_of_eq_false (eq_false h')
      rw [e1]
      exact add_nonneg (set0' _) δ0
  -- the main term
  obtain ⟨φ, hφ⟩ : ∃ φ : Site l' → ℝ, φ = fun a => (1 + rhoSet P.dat' U' a) ^ k := ⟨_, rfl⟩
  have φ0 : ∀ a, 0 ≤ φ a := fun a => by
    rw [hφ]
    exact pow_nonneg (by linarith [set0' a]) _
  have mix := liftJ_mixed hP.grid.map.onto (c' := P.dat'.mass) (φ := φ) (S' := S') (U := U')
    (C := Ck) mpos' φ0 hCk (fun v hv => by
      have h1 := hE.2 S' hS' I v
      have e : restrictTo (cellSet (l := l') part' I) v = v := by
        rw [← hU']
        funext a
        unfold restrictTo
        split_ifs with h
        · rfl
        · exact (hv a h).symm
      rw [e, ← hU'] at h1
      rw [hφ]
      exact h1) g gU
  have chat : (fun x => P.dat'.mass (fibreSite P.a₀ x) / fibreCard P.a₀ (fibreSite P.a₀ x)) =
      P.chat := by
    funext z
    unfold LiftData.chat
    rfl
  rw [chat] at mix
  have N0 : 0 ≤ wNorm (4 / 3) P.dat.mass g := highLift_wNorm_nonneg _ mpos _
  have main : wNorm 4 P.dat.mass (fun y => (((1 + rhoSet P.dat U y) ^ k : ℝ) : ℂ) *
      (liftJ P.a₀ S' *ᵥ g) y) ≤ K * (1 + δ) ^ k * Ck * K * wNorm (4 / 3) P.dat.mass g := by
    have h1 := highLift_four_mass mpos cpos K1 cmp (fun y =>
      (((1 + rhoSet P.dat U y) ^ k : ℝ) : ℂ) * (liftJ P.a₀ S' *ᵥ g) y)
    have h2 : wNorm 4 P.chat (fun y => (((1 + rhoSet P.dat U y) ^ k : ℝ) : ℂ) *
        (liftJ P.a₀ S' *ᵥ g) y) ≤ (1 + δ) ^ k * wNorm 4 P.chat
          (fun y => (φ (fibreSite P.a₀ y) : ℂ) * (liftJ P.a₀ S' *ᵥ g) y) := by
      refine highLift_four_le cpos (pow_nonneg (by linarith) _) fun y => ?_
      rw [norm_mul, norm_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Complex.norm_of_nonneg (pow_nonneg (by linarith [set0 y]) _),
        Complex.norm_of_nonneg (φ0 _), hφ]
      simp only
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith [set0 y]) ?_ _
      have a1 := setle y
      have a2 := mul_nonneg δ0 (set0' (fibreSite P.a₀ y))
      linarith
    have h3 := highLift_fourThirds_mass mpos cpos K1 cmp g
    have K0 : 0 ≤ K := by linarith
    have q : 0 ≤ (1 + δ) ^ k := pow_nonneg (by linarith) _
    refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (mix.trans (mul_le_mul_of_nonneg_left h3 hCk)) q)) K0).trans_eq (by ring))
  -- the two terms
  have split : wNorm 4 P.dat.mass (fun y => (((1 + rhoSet P.dat U y) ^ k : ℝ) : ℂ) *
      (S *ᵥ g) y) ≤
      wNorm 4 P.dat.mass (fun y => (((1 + rhoSet P.dat U y) ^ k : ℝ) : ℂ) *
        (liftJ P.a₀ S' *ᵥ g) y) +
      wNorm 4 P.dat.mass (fun y => (((1 + rhoSet P.dat U y) ^ k : ℝ) : ℂ) *
        ((S - liftJ P.a₀ S') *ᵥ g) y) := by
    refine le_trans (le_of_eq (congrArg _ (funext fun y => ?_))) (highLift_four_add mpos _ _)
    rw [sub_mulVec, Pi.sub_apply]
    ring
  have coef : K * (1 + δ) ^ k * Ck * K + ε ≤ (1 + 1 / P.u) * Ck + 1 / P.u := by
    have h1 : K * K * (1 + δ) ^ k ≤ 1 + 1 / P.u := by
      have a1 : K * K ≤ 1 + 5 * ε := by
        have := mul_le_mul_of_nonneg_left ε4 ε0
        rw [hK]
        linarith
      have a2 := mul_le_mul a1 fk (pow_nonneg (by linarith) _) (by linarith)
      refine a2.trans ?_
      have v0 : 0 < 1 / P.u := one_div_pos.2 hu0
      have e1 : 1 / (4 * P.u) = 1 / P.u / 4 := by
        rw [div_div, mul_comm]
      have e2 : ε ≤ 1 / P.u / 16 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        linarith
      have v1 : 1 / P.u ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hu16
      have a3 := mul_le_mul e2 v1 v0.le (by positivity)
      rw [e1]
      linear_combination 5 * e2 + (5 / 4 : ℝ) * a3 + (443 / 1024 : ℝ) * v0.le
    have h2 := mul_le_mul_of_nonneg_right h1 hCk
    have h3 : ε ≤ 1 / P.u := by
      rw [le_div_iff₀ hu0]
      linarith
    linear_combination h2 + h3
  rw [← hε] at err
  refine split.trans ((add_le_add main err).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right coef N0

end AndersonEdge
