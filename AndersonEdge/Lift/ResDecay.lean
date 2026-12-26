module

public import AndersonEdge.Lift.Residual
public import AndersonEdge.Lift.Scale
public import AndersonEdge.Restart.Decay

/-!
# Decay with residuals

§23.3 [sub:warm-lift-3] and §23.4 [sub:warm-lift-4]: the form bounds of the marked diagonal and of
the signed blocks, (23.5) [eq:G44] for a pencil with a potential, a residual and a field, and the
decay at a fixed rate for the height `u⁷`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The two definitions of the torus distance agree. -/
private lemma resDecay_dist (x y : Site l) : torusDist x y = Anderson2D.torusDist x y := rfl

/-- A sum over the torus does not change under a translation. -/
private lemma resDecay_shift (e : Site l) (F : Site l → ℝ) : ∑ x, F (x + e) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight e) F

/-! ### The form of `4 − A` and the squares -/

/-- The form of `4 − A` is the sum of the squared differences over the bonds. -/
private lemma resDecay_energy (f : Site l → ℂ) :
    (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) *ᵥ f)).re =
      (∑ x, ‖f (x + (1, 0)) - f x‖ ^ 2) + ∑ x, ‖f (x + (0, 1)) - f x‖ ^ 2 := by
  have hA : ∀ x, (Anderson2D.hopping l *ᵥ f) x =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := fun x => by
    simp only [mulVec, dotProduct, Anderson2D.hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hswap : ∀ a b : ℂ, (star a * b).re = (star b * a).re := fun a b => by
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hback : ∀ e : Site l,
      ∑ x, (star (f x) * f (x - e)).re = ∑ x, (star (f x) * f (x + e)).re := fun e => by
    rw [← resDecay_shift e fun x => (star (f x) * f (x - e)).re]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_sub_cancel_right, hswap]
  have hsq : ∀ e : Site l, ∑ x, ‖f (x + e) - f x‖ ^ 2 =
      2 * (∑ x, ‖f x‖ ^ 2) - 2 * ∑ x, (star (f x) * f (x + e)).re := fun e => by
    have p : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star b * a).re := fun a b => by
      simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
      ring
    simp only [p, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      resDecay_shift e fun x => ‖f x‖ ^ 2]
    ring
  have hterm : ∀ x, (star (f x) *
      ((((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) *ᵥ f) x)).re =
      4 * ‖f x‖ ^ 2 - ((star (f x) * f (x + (1, 0))).re + (star (f x) * f (x - (1, 0))).re +
        (star (f x) * f (x + (0, 1))).re + (star (f x) * f (x - (0, 1))).re) := fun x => by
    have h4 : (star (f x) * ((4 : ℂ) * f x)).re = 4 * ‖f x‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hA,
      mul_sub, Complex.sub_re, h4]
    simp only [mul_add, Complex.add_re]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  rw [Finset.sum_congr rfl fun x _ => hterm x, hsq, hsq]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hback, hback]
  ring

omit [NeZero l] in
/-- A sum over a square of side `m ≤ l` as a double sum over the offsets. -/
private lemma resDecay_box {m : ℕ} (hm : m ≤ l) (x : Site l) (F : Site l → ℝ) :
    ∑ y ∈ Packet.latBox x m m, F y =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F (x + ((i : ZMod l), (j : ZMod l))) := by
  unfold Packet.latBox
  rw [Finset.sum_image, Finset.sum_product]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Prod.add_def]
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at ha hb
    have cast : ∀ i j : ℕ, i < m → j < m → (i : ZMod l) = j → i = j := fun i j hi hj e => by
      have := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (hi.trans_le hm), ZMod.val_natCast_of_lt (hj.trans_le hm)]
        at this
    exact Prod.ext (cast _ _ ha.1 hb.1 (add_left_cancel (congrArg Prod.fst hab)))
      (cast _ _ ha.2 hb.2 (add_left_cancel (congrArg Prod.snd hab)))

/-- The translates of `p × r` offsets count every site `pr` times. -/
private lemma resDecay_average (p r : ℕ) (F : Site l → ℝ) :
    ∑ a : Site l, ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range r,
      F (a + ((i : ZMod l), (j : ZMod l))) = (p : ℝ) * r * ∑ x, F x := by
  rw [Finset.sum_comm]
  have e : ∀ i ∈ Finset.range p, ∑ a : Site l, ∑ j ∈ Finset.range r,
      F (a + ((i : ZMod l), (j : ZMod l))) = (r : ℝ) * ∑ x, F x := fun i _ => by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => resDecay_shift _ F, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- The one-dimensional sup bound: `|v_i|² ≤ m⁻¹∑|v|² + 2‖∂v‖‖v‖` on an interval of `m`
points. -/
private lemma resDecay_sup {m : ℕ} (v : ℕ → ℂ) {i : ℕ} (hi : i < m) :
    ‖v i‖ ^ 2 ≤ (∑ k ∈ Finset.range m, ‖v k‖ ^ 2) / m +
      2 * (Real.sqrt (∑ k ∈ Finset.range (m - 1), ‖v (k + 1) - v k‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range m, ‖v k‖ ^ 2)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ k ∈ Finset.range m, ‖v k‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ k ∈ Finset.range (m - 1), ‖v (k + 1) - v k‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN, ← hB]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hstep : ∑ k ∈ Finset.range (m - 1), |‖v (k + 1)‖ ^ 2 - ‖v k‖ ^ 2| ≤
      2 * (Real.sqrt B * Real.sqrt N) := by
    have h1 : ∑ k ∈ Finset.range (m - 1), ‖v (k + 1)‖ ^ 2 ≤ N := by
      have e : m - 1 + 1 = m := by omega
      have := Finset.sum_range_succ' (fun k => ‖v k‖ ^ 2) (m - 1)
      rw [e, ← hN] at this
      linarith [sq_nonneg ‖v 0‖]
    have h2 : ∑ k ∈ Finset.range (m - 1), ‖v k‖ ^ 2 ≤ N :=
      hN ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le m 1))
        fun _ _ _ => sq_nonneg _
    have h3 : Real.sqrt (∑ k ∈ Finset.range (m - 1), (‖v (k + 1)‖ + ‖v k‖) ^ 2) ≤
        2 * Real.sqrt N := by
      have h4 : ∑ k ∈ Finset.range (m - 1), (‖v (k + 1)‖ + ‖v k‖) ^ 2 ≤ 4 * N := by
        have h5 : ∀ k ∈ Finset.range (m - 1), (‖v (k + 1)‖ + ‖v k‖) ^ 2 ≤
            2 * ‖v (k + 1)‖ ^ 2 + 2 * ‖v k‖ ^ 2 := fun k _ => by
          nlinarith [sq_nonneg (‖v (k + 1)‖ - ‖v k‖)]
        refine (Finset.sum_le_sum h5).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith
      refine (Real.sqrt_le_sqrt h4).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h6 : ∀ k ∈ Finset.range (m - 1), |‖v (k + 1)‖ ^ 2 - ‖v k‖ ^ 2| ≤
        ‖v (k + 1) - v k‖ * (‖v (k + 1)‖ + ‖v k‖) := fun k _ => by
      have hs : 0 ≤ ‖v (k + 1)‖ + ‖v k‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [sq_sub_sq, abs_mul, abs_of_nonneg hs, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) hs
    refine (Finset.sum_le_sum h6).trans ?_
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    rw [← hB, show 2 * (Real.sqrt B * Real.sqrt N) = Real.sqrt B * (2 * Real.sqrt N) by ring]
    exact mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
  have tele : ∀ a b : ℕ, a ≤ b → b < m →
      |‖v b‖ ^ 2 - ‖v a‖ ^ 2| ≤ 2 * (Real.sqrt B * Real.sqrt N) := fun a b hab hb => by
    have e : ∑ k ∈ Finset.Ico a b, (‖v (k + 1)‖ ^ 2 - ‖v k‖ ^ 2) = ‖v b‖ ^ 2 - ‖v a‖ ^ 2 := by
      rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub fun k => ‖v k‖ ^ 2,
        Finset.sum_range_sub fun k => ‖v k‖ ^ 2]
      ring
    have hsub : Finset.Ico a b ⊆ Finset.range (m - 1) := fun k hk => by
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    rw [← e]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans hstep)
  have hdiff : ∀ j ∈ Finset.range m, ‖v i‖ ^ 2 ≤ ‖v j‖ ^ 2 + 2 * (Real.sqrt B * Real.sqrt N) :=
    fun j hj => by
    rw [Finset.mem_range] at hj
    rcases le_total j i with h | h
    · linarith [(abs_le.1 (tele j i h hi)).2]
    · linarith [(abs_le.1 (tele i j h hj)).1]
  have hsum := Finset.sum_le_sum hdiff
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    nsmul_eq_mul, ← hN] at hsum
  rw [div_add' _ _ _ hm0.ne', le_div_iff₀ hm0]
  linarith

/-- The fourth power sum on a square of side `m`, by the sup bounds in the two directions. -/
private lemma resDecay_fourth (m : ℕ) (g : ℕ → ℕ → ℂ) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (‖g i j‖ ^ 2) ^ 2 ≤
      ((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖g i j‖ ^ 2) / m +
        2 * (Real.sqrt (∑ i ∈ Finset.range (m - 1), ∑ j ∈ Finset.range m,
            ‖g (i + 1) j - g i j‖ ^ 2) *
          Real.sqrt (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖g i j‖ ^ 2))) *
      ((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖g i j‖ ^ 2) / m +
        2 * (Real.sqrt (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m - 1),
            ‖g i (j + 1) - g i j‖ ^ 2) *
          Real.sqrt (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖g i j‖ ^ 2))) := by
  have line : ∀ (b n : ℕ → ℝ), (∀ k, 0 ≤ b k) → (∀ k, 0 ≤ n k) →
      ∑ k ∈ Finset.range m, (n k / m + 2 * (Real.sqrt (b k) * Real.sqrt (n k))) ≤
        (∑ k ∈ Finset.range m, n k) / m +
          2 * (Real.sqrt (∑ k ∈ Finset.range m, b k) *
            Real.sqrt (∑ k ∈ Finset.range m, n k)) := fun b n hb hn => by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sum_sqrt_mul_sqrt_le _ hb hn) zero_le_two)
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, R = fun j => (∑ i ∈ Finset.range m, ‖g i j‖ ^ 2) / m +
      2 * (Real.sqrt (∑ i ∈ Finset.range (m - 1), ‖g (i + 1) j - g i j‖ ^ 2) *
        Real.sqrt (∑ i ∈ Finset.range m, ‖g i j‖ ^ 2)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℝ, C = fun i => (∑ j ∈ Finset.range m, ‖g i j‖ ^ 2) / m +
      2 * (Real.sqrt (∑ j ∈ Finset.range (m - 1), ‖g i (j + 1) - g i j‖ ^ 2) *
        Real.sqrt (∑ j ∈ Finset.range m, ‖g i j‖ ^ 2)) := ⟨_, rfl⟩
  have pt : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, (‖g i j‖ ^ 2) ^ 2 ≤ C i * R j := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    have a1 : ‖g i j‖ ^ 2 ≤ R j := by
      rw [hR]; exact resDecay_sup (fun k => g k j) hi
    have a2 : ‖g i j‖ ^ 2 ≤ C i := by
      rw [hC]; exact resDecay_sup (fun k => g i k) hj
    rw [sq (‖g i j‖ ^ 2)]
    exact mul_le_mul a2 a1 (sq_nonneg _) ((sq_nonneg _).trans a2)
  have hR0 : 0 ≤ ∑ j ∈ Finset.range m, R j := by
    rw [hR]; exact Finset.sum_nonneg fun _ _ => by positivity
  have hC0 : 0 ≤ ∑ i ∈ Finset.range m, C i := by
    rw [hC]; exact Finset.sum_nonneg fun _ _ => by positivity
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => pt i hi j hj).trans ?_
  rw [← Finset.sum_mul_sum, mul_comm (∑ i ∈ Finset.range m, C i)]
  refine mul_le_mul ?_ ?_ hC0 (le_trans hR0 ?_)
  all_goals
    first
    | rw [hR]
      refine (line _ _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
      simp only [Finset.sum_comm (s := Finset.range m) (t := Finset.range (m - 1))]
      rw [Finset.sum_comm (f := fun j i => ‖g i j‖ ^ 2)]
    | rw [hC]
      exact line _ _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- (23.1) [eq:localdiag] on one square paired against `|g|²`: Cauchy–Schwarz, the fourth power
sum and Young's inequality. -/
private lemma resDecay_square {m : ℕ} {h Cq ε : ℝ} (hCq : 0 ≤ Cq) (hε : 0 < ε) (h0 : 0 ≤ h)
    (hm : 1 / (m : ℝ) ≤ 2 * h) (q : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℂ)
    (hq : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, q i j ^ 2 ≤ Cq * h ^ 2) :
    |∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, q i j * ‖g i j‖ ^ 2| ≤
      ε / 4 * ((∑ i ∈ Finset.range (m - 1), ∑ j ∈ Finset.range m, ‖g (i + 1) j - g i j‖ ^ 2) +
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m - 1), ‖g i (j + 1) - g i j‖ ^ 2) +
      (2 * Real.sqrt Cq + 2 * Cq / ε) * h ^ 2 *
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖g i j‖ ^ 2 := by
  have F := resDecay_fourth m g
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖g i j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B, B = ∑ i ∈ Finset.range (m - 1), ∑ j ∈ Finset.range m,
    ‖g (i + 1) j - g i j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B, B = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m - 1),
    ‖g i (j + 1) - g i j‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN, ← hB₁, ← hB₂] at F ⊢
  have N0 : 0 ≤ N := hN ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have B10 : 0 ≤ B₁ := hB₁ ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have B20 : 0 ≤ B₂ := hB₂ ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs : |∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, q i j * ‖g i j‖ ^ 2| ≤
      Real.sqrt (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, q i j ^ 2) *
        Real.sqrt (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (‖g i j‖ ^ 2) ^ 2) := by
    simp only [← Finset.sum_product']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (sq_nonneg (‖g _ _‖))]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
    simp only [sq_abs]
  have s1 : Real.sqrt (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, q i j ^ 2) ≤
      Real.sqrt Cq * h := by
    refine (Real.sqrt_le_sqrt hq).trans_eq ?_
    rw [Real.sqrt_mul hCq, Real.sqrt_sq h0]
  have s2 : Real.sqrt (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (‖g i j‖ ^ 2) ^ 2) ≤
      2 * h * N + (Real.sqrt B₁ + Real.sqrt B₂) * Real.sqrt N := by
    have X0 : 0 ≤ N / m + 2 * (Real.sqrt B₁ * Real.sqrt N) := by positivity
    have Y0 : 0 ≤ N / m + 2 * (Real.sqrt B₂ * Real.sqrt N) := by positivity
    have h1 : N / m ≤ 2 * h * N := by
      rw [div_eq_mul_one_div, mul_comm (2 * h)]
      exact mul_le_mul_of_nonneg_left hm N0
    have h2 : Real.sqrt (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (‖g i j‖ ^ 2) ^ 2) ≤
        ((N / m + 2 * (Real.sqrt B₁ * Real.sqrt N)) +
          (N / m + 2 * (Real.sqrt B₂ * Real.sqrt N))) / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      refine F.trans ?_
      nlinarith [sq_nonneg ((N / m + 2 * (Real.sqrt B₁ * Real.sqrt N)) -
        (N / m + 2 * (Real.sqrt B₂ * Real.sqrt N)))]
    refine h2.trans ?_
    linarith
  have young : ∀ B : ℝ, 0 ≤ B →
      Real.sqrt Cq * h * (Real.sqrt B * Real.sqrt N) ≤ ε / 4 * B + Cq / ε * h ^ 2 * N := by
    intro B hB
    have e1 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
    have e2 : (Real.sqrt Cq * h * Real.sqrt N) ^ 2 = Cq * h ^ 2 * N := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hCq, Real.sq_sqrt N0]
    have key : ∀ a b : ℝ, a * b ≤ ε / 4 * a ^ 2 + b ^ 2 / ε := fun a b => by
      have e : ε / 4 * a ^ 2 + b ^ 2 / ε - a * b = (ε * a - 2 * b) ^ 2 / (4 * ε) := by
        field_simp
        ring
      have : 0 ≤ (ε * a - 2 * b) ^ 2 / (4 * ε) := by positivity
      linarith
    have := key (Real.sqrt B) (Real.sqrt Cq * h * Real.sqrt N)
    rw [e1, e2] at this
    calc _ = Real.sqrt B * (Real.sqrt Cq * h * Real.sqrt N) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  refine cs.trans ((mul_le_mul s1 s2 (Real.sqrt_nonneg _) (by positivity)).trans ?_)
  have y1 := young B₁ B10
  have y2 := young B₂ B20
  have e : Real.sqrt Cq * h * (2 * h * N + (Real.sqrt B₁ + Real.sqrt B₂) * Real.sqrt N) =
      2 * Real.sqrt Cq * h ^ 2 * N + Real.sqrt Cq * h * (Real.sqrt B₁ * Real.sqrt N) +
        Real.sqrt Cq * h * (Real.sqrt B₂ * Real.sqrt N) := by ring
  have e' : (2 * Real.sqrt Cq + 2 * Cq / ε) * h ^ 2 * N =
      2 * Real.sqrt Cq * h ^ 2 * N + Cq / ε * h ^ 2 * N + Cq / ε * h ^ 2 * N := by ring
  rw [e, e']
  linarith

/-! ### Operator norms -/

/-- An operator bound stays true for a larger constant. -/
private lemma resDecay_norm_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (h : t ≤ t') (hM : OpNormLe M t) : OpNormLe M t' := fun v =>
  (hM v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `n` matrices of norm at most `t` have a sum of norm at most `nt`. -/
private lemma resDecay_norm_sum {n : ℕ} (M : Fin n → Matrix (Site l) (Site l) ℂ) {t : ℝ}
    (hM : ∀ j, OpNormLe (M j) t) : OpNormLe (∑ j, M j) (n * t) := by
  intro v
  have e : ∀ a, ‖((∑ j, M j) *ᵥ v) a‖ ^ 2 ≤ n * ∑ j, ‖(M j *ᵥ v) a‖ ^ 2 := fun a => by
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin]
  refine (Finset.sum_le_sum fun a _ => e a).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hM j v)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- One layer under a weight `α` of size at most `t ≤ 1`: the matrix with the entries
`(e^{α_x − α_y} − 1)D_{xy}` has norm at most `9tb`. -/
private lemma resDecay_conj_layer {D M : Matrix (Site l) (Site l) ℂ} {b t : ℝ}
    (hD : OpNormLe D b) (ht1 : t ≤ 1) {α : Site l → ℝ} (hα : ∀ x, |α x| ≤ t)
    (hM : ∀ x y, M x y = ((Real.exp (α x - α y) - 1 : ℝ) : ℂ) * D x y) :
    OpNormLe M (9 * t * b) := by
  intro v
  obtain ⟨w₁, hw₁⟩ : ∃ w : Site l → ℂ, w = fun y => ((Real.exp (-α y) : ℝ) : ℂ) * v y :=
    ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w : Site l → ℂ, w = fun y => ((Real.exp (-α y) - 1 : ℝ) : ℂ) * v y :=
    ⟨_, rfl⟩
  have e : ∀ x, (M *ᵥ v) x =
      ((Real.exp (α x) - 1 : ℝ) : ℂ) * (D *ᵥ w₁) x + (D *ᵥ w₂) x := fun x => by
    simp only [mulVec, dotProduct, hM, hw₁, hw₂]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg (α x), Real.exp_add]
    push_cast
    ring
  have small : ∀ s : ℝ, |s| ≤ t → |Real.exp s - 1| ≤ 2 * t := fun s hs =>
    (Real.abs_exp_sub_one_le (hs.trans ht1)).trans (mul_le_mul_of_nonneg_left hs zero_le_two)
  have neg : ∀ y, |-α y| ≤ t := fun y => by rw [abs_neg]; exact hα y
  have n1 : ∀ y, ‖w₁ y‖ ^ 2 ≤ 9 * ‖v y‖ ^ 2 := fun y => by
    have h1 : Real.exp (-α y) ≤ 3 := by
      refine (Real.exp_le_exp.2 ((le_abs_self _).trans ((neg y).trans ht1))).trans ?_
      linarith [Real.exp_one_lt_d9]
    have h2 : ‖w₁ y‖ ≤ 3 * ‖v y‖ := by
      rw [hw₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq ?_
    ring
  have n2 : ∀ y, ‖w₂ y‖ ^ 2 ≤ (2 * t) ^ 2 * ‖v y‖ ^ 2 := fun y => by
    have h2 : ‖w₂ y‖ ≤ 2 * t * ‖v y‖ := by
      rw [hw₂, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (small _ (neg y)) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq ?_
    ring
  have pt : ∀ x, ‖(M *ᵥ v) x‖ ^ 2 ≤
      2 * ((2 * t) ^ 2 * ‖(D *ᵥ w₁) x‖ ^ 2) + 2 * ‖(D *ᵥ w₂) x‖ ^ 2 := fun x => by
    have h1 : ‖(M *ᵥ v) x‖ ≤ 2 * t * ‖(D *ᵥ w₁) x‖ + ‖(D *ᵥ w₂) x‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (small _ (hα x)) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (2 * t * ‖(D *ᵥ w₁) x‖ - ‖(D *ᵥ w₂) x‖)]
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ x, ‖v x‖ ^ 2 := ⟨_, rfl⟩
  have V0 : 0 ≤ V := hV ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have d1 : ∑ x, ‖(D *ᵥ w₁) x‖ ^ 2 ≤ b ^ 2 * (9 * V) := by
    refine (hD w₁).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [hV, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => n1 y
  have d2 : ∑ x, ‖(D *ᵥ w₂) x‖ ^ 2 ≤ b ^ 2 * ((2 * t) ^ 2 * V) := by
    refine (hD w₂).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [hV, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => n2 y
  refine (Finset.sum_le_sum fun x _ => pt x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hV]
  have a1 := mul_le_mul_of_nonneg_left d1 (sq_nonneg (2 * t))
  have a0 : 0 ≤ t ^ 2 * b ^ 2 * V := by positivity
  nlinarith

omit [NeZero l] in
/-- A sum of real symmetric matrices, with the sign changed, is real symmetric. -/
private lemma resDecay_realSym {n : ℕ} (D : Fin n → Matrix (Site l) (Site l) ℂ)
    (h : ∀ j, RealSym (D j)) : RealSym (-(∑ j, D j)) := by
  refine ⟨Matrix.IsHermitian.neg ?_, fun x y => ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (h j).1.eq
  · rw [Matrix.neg_apply, Matrix.sum_apply, Complex.neg_im, Complex.im_sum,
      Finset.sum_eq_zero fun j _ => (h j).2 x y, neg_zero]

/-! ### Constants -/

/-- The form bound of (22.3) [eq:G29] is monotone in the scale. -/
private lemma resDecay_form_mono {κ κ' : ℝ} (h : κ ≤ κ') {Z : Site l → ℝ} (hZ : PotForm κ Z) :
    PotForm κ' Z := fun f =>
  (hZ f).trans (add_le_add_right (mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)

omit [NeZero l] in
/-- The logarithmic factor of the kernel bound at the scale `Ah²`. -/
private lemma resDecay_log {h A : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (hl : 2 ≤ h * l) (hA : 1 ≤ A) :
    1 + |Real.log (A * h ^ 2)| + 1 / ((l : ℝ) ^ 2 * (A * h ^ 2)) ≤
      2 + Real.log A + 2 * Real.log (1 / h) := by
  have hA0 : 0 < A := by linarith
  have e : Real.log (A * h ^ 2) = Real.log A - 2 * Real.log (1 / h) := by
    rw [Real.log_mul hA0.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  have a0 : 0 ≤ Real.log A := Real.log_nonneg hA
  have a1 : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((one_le_div h0).2 h1)
  have a2 : |Real.log (A * h ^ 2)| ≤ Real.log A + 2 * Real.log (1 / h) := by
    rw [e, abs_le]
    constructor <;> linarith
  have a3 : 1 / ((l : ℝ) ^ 2 * (A * h ^ 2)) ≤ 1 := by
    have h4 : 1 ≤ (h * l) ^ 2 := one_le_pow₀ (by linarith)
    have h5 : 1 ≤ (l : ℝ) ^ 2 * (A * h ^ 2) := by
      calc (1 : ℝ) ≤ (h * l) ^ 2 * A := one_le_mul_of_one_le_of_one_le h4 hA
        _ = (l : ℝ) ^ 2 * (A * h ^ 2) := by ring
    exact div_le_one_of_le₀ h5 (by linarith)
  linarith

/-- A constant is absorbed by a power of `u ≥ 2`. -/
private lemma resDecay_absorb {u K : ℝ} (hu : 2 ≤ u) (hK : 0 ≤ K) :
    K ≤ Real.exp (K / Real.log 2 * Real.log u) := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Real.log 2 ≤ Real.log u := Real.log_le_log two_pos hu
  have h2 : K ≤ K / Real.log 2 * Real.log u := by
    calc K = K / Real.log 2 * Real.log 2 := (div_mul_cancel₀ K l2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_nonneg hK l2.le)
  linarith [Real.add_one_le_exp (K / Real.log 2 * Real.log u)]

omit [NeZero l] in
/-- A kernel with size `P ≤ e^b` and rate `q ≥ e^{−b}h` per site has the decay with parameter
`b`. -/
private lemma resDecay_kernel {h b P q : ℝ} (hP : P ≤ Real.exp b) (hq : Real.exp (-b) * h ≤ q)
    {G : Matrix (Site l) (Site l) ℂ}
    (hG : ∀ x y, ‖G x y‖ ≤ P * Real.exp (-(q * Anderson2D.torusDist x y))) :
    ExpKernel h b G := by
  intro x y
  refine (hG x y).trans (mul_le_mul hP (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
    (Real.exp_pos _).le)
  rw [resDecay_dist, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)

end

/-- The marked diagonal of §23.3 [sub:warm-lift-3]: under (23.1) [eq:localdiag] its form is at most
an arbitrarily small multiple of the kinetic form plus `Ch²‖f‖²`, uniformly in the mesh, by the
interpolation of `L⁴` between `L²` and `L⁸`. -/
theorem localDiag_form (Cq ε : ℝ) (hCq : 0 ≤ Cq) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (h : ℝ) (q : Site l → ℝ), 0 < h → h ≤ 1 → 2 ≤ h * l → LocalDiag h Cq q →
    ∀ f : Site l → ℂ, |∑ x, q x * ‖f x‖ ^ 2| ≤
      ε * (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        Anderson2D.hopping l) *ᵥ f)).re +
        C * h ^ 2 * ∑ x, ‖f x‖ ^ 2 := by
  refine ⟨2 * Real.sqrt Cq + 2 * Cq / ε + 1, by positivity, ?_⟩
  intro l _ h q h0 h1 hl hq f
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊1 / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ h0, one_mul]
    exact h1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmh : h * m ≤ 1 := by
    have : (m : ℝ) ≤ 1 / h := hm ▸ Nat.floor_le (by positivity)
    rwa [le_div_iff₀ h0, mul_comm] at this
  have hm2 : 1 / (m : ℝ) ≤ 2 * h := by
    have : 1 / h < m + 1 := hm ▸ Nat.lt_floor_add_one (1 / h)
    rw [div_lt_iff₀ h0] at this
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hml : m ≤ l := by
    have : (m : ℝ) ≤ l := by
      by_contra hc
      have := mul_lt_mul_of_pos_left (not_le.1 hc) h0
      linarith
    exact_mod_cast this
  obtain ⟨G₁, hG₁⟩ : ∃ G : Site l → ℝ, G = fun x => ‖f (x + (1, 0)) - f x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G : Site l → ℝ, G = fun x => ‖f (x + (0, 1)) - f x‖ ^ 2 := ⟨_, rfl⟩
  have G10 : 0 ≤ ∑ x, G₁ x := hG₁ ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have G20 : 0 ≤ ∑ x, G₂ x := hG₂ ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ x, ‖f x‖ ^ 2 := ⟨_, rfl⟩
  have V0 : 0 ≤ V := hV ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * Real.sqrt Cq + 2 * Cq / ε := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have key : ∀ a : Site l,
      |∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        q (a + ((i : ZMod l), (j : ZMod l))) * ‖f (a + ((i : ZMod l), (j : ZMod l)))‖ ^ 2| ≤
      ε / 4 * ((∑ i ∈ Finset.range (m - 1), ∑ j ∈ Finset.range m,
          G₁ (a + ((i : ZMod l), (j : ZMod l)))) +
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m - 1),
          G₂ (a + ((i : ZMod l), (j : ZMod l)))) +
      K * h ^ 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        ‖f (a + ((i : ZMod l), (j : ZMod l)))‖ ^ 2 := fun a => by
    have s1 : ∀ i j : ℕ, a + (((i + 1 : ℕ) : ZMod l), (j : ZMod l)) =
        a + ((i : ZMod l), (j : ZMod l)) + (1, 0) := fun i j => by
      refine Prod.ext ?_ ?_ <;> simp [add_assoc]
    have s2 : ∀ i j : ℕ, a + ((i : ZMod l), ((j + 1 : ℕ) : ZMod l)) =
        a + ((i : ZMod l), (j : ZMod l)) + (0, 1) := fun i j => by
      refine Prod.ext ?_ ?_ <;> simp [add_assoc]
    have hbox : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        q (a + ((i : ZMod l), (j : ZMod l))) ^ 2 ≤ Cq * h ^ 2 := by
      rw [← resDecay_box hml a fun y => q y ^ 2]
      exact hq a m hm1 hml hmh
    have S := resDecay_square hCq hε h0.le hm2
      (fun i j => q (a + ((i : ZMod l), (j : ZMod l))))
      (fun i j => f (a + ((i : ZMod l), (j : ZMod l)))) hbox
    simp only [s1, s2, ← hK] at S
    simp only [hG₁, hG₂]
    exact S
  have total : (m : ℝ) * m * |∑ x, q x * ‖f x‖ ^ 2| ≤
      (m : ℝ) * m * (ε / 4 * ((∑ x, G₁ x) + ∑ x, G₂ x) + K * h ^ 2 * V) := by
    have e : (m : ℝ) * m * |∑ x, q x * ‖f x‖ ^ 2| =
        |∑ a : Site l, ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          q (a + ((i : ZMod l), (j : ZMod l))) * ‖f (a + ((i : ZMod l), (j : ZMod l)))‖ ^ 2| := by
      rw [resDecay_average m m fun y => q y * ‖f y‖ ^ 2, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) * m)]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => key a).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      resDecay_average (m - 1) m G₁, resDecay_average m (m - 1) G₂,
      resDecay_average m m fun y => ‖f y‖ ^ 2, ← hV]
    have c : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have t1 : ((m - 1 : ℕ) : ℝ) * m * ∑ x, G₁ x ≤ (m : ℝ) * m * ∑ x, G₁ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c m0) G10
    have t2 : (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ∑ x, G₂ x ≤ (m : ℝ) * m * ∑ x, G₂ x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c m0) G20
    refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity))
      le_rfl).trans_eq ?_
    ring
  have main := le_of_mul_le_mul_left total (by positivity)
  have E : (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      Anderson2D.hopping l) *ᵥ f)).re = (∑ x, G₁ x) + ∑ x, G₂ x := by
    rw [resDecay_energy, hG₁, hG₂]
  rw [E, ← hK, ← hV]
  refine main.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg G10 G20))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) V0))

/-- The signed blocks under an exponential conjugation, §23.3 [sub:warm-lift-3]: for a weight of
scaled slope `s` with `sK ≤ 1` the conjugated sum of all layers changes by at most `CsK³h²` in
operator norm, and the sum itself is at most `K²h²`. -/
theorem layers_conj : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h K s : ℝ) (nl : ℕ)
    (cg : Fin nl → CellGrid l) (D : Fin nl → Matrix (Site l) (Site l) ℂ) (φ : Site l → ℝ), 0 < h →
    SignedLayers h K cg D → 0 ≤ s → s * K ≤ 1 →
    (∀ x y, |φ x - φ y| ≤ s * (h * torusDist x y)) →
      OpNormLe (∑ j, D j) (K ^ 2 * h ^ 2) ∧
      OpNormLe (Matrix.of fun x y => (((Real.exp (φ x - φ y) - 1 : ℝ) : ℂ)) * (∑ j, D j) x y)
        (C * s * K ^ 3 * h ^ 2) := by
  refine ⟨9, by norm_num, ?_⟩
  intro l _ h K s nl cg D φ _ hD hs hsK hφ
  have hK0 : 0 ≤ K := zero_le_one.trans hD.one_le
  have hb : 0 ≤ K * h ^ 2 := mul_nonneg hK0 (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · refine resDecay_norm_mono (mul_nonneg (Nat.cast_nonneg _) hb) ?_
      (resDecay_norm_sum D hD.norm)
    refine (mul_le_mul_of_nonneg_right hD.layers hb).trans_eq ?_
    ring
  have layer : ∀ j, OpNormLe (Matrix.of fun x y =>
      ((Real.exp (φ x - φ y) - 1 : ℝ) : ℂ) * D j x y) (9 * (s * K) * (K * h ^ 2)) := by
    intro j
    obtain ⟨r, hr⟩ : ∃ r : Site l → Site l,
        r = fun x => Classical.epsilon fun z => (cg j).cell z = (cg j).cell x := ⟨_, rfl⟩
    have r1 : ∀ x, (cg j).cell (r x) = (cg j).cell x := fun x => by
      rw [hr]
      exact Classical.epsilon_spec (p := fun z => (cg j).cell z = (cg j).cell x) ⟨x, rfl⟩
    have r2 : ∀ x y, (cg j).cell x = (cg j).cell y → r x = r y := fun x y e => by
      simp only [hr, e]
    refine resDecay_conj_layer (α := fun x => φ x - φ (r x)) (hD.norm j) hsK
      (fun x => ?_) (fun x y => ?_)
    · exact (hφ x (r x)).trans (mul_le_mul_of_nonneg_left (hD.range j x (r x) (r1 x).symm) hs)
    · rw [Matrix.of_apply]
      by_cases hc : (cg j).cell x = (cg j).cell y
      · rw [r2 x y hc, sub_sub_sub_cancel_right]
      · rw [hD.block j x y hc, mul_zero, mul_zero]
  have e : (Matrix.of fun x y => ((Real.exp (φ x - φ y) - 1 : ℝ) : ℂ) * (∑ j, D j) x y) =
      ∑ j, Matrix.of fun x y => ((Real.exp (φ x - φ y) - 1 : ℝ) : ℂ) * D j x y := by
    ext x y
    simp only [Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [e]
  have t0 : 0 ≤ 9 * (s * K) * (K * h ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hs hK0)) hb
  refine resDecay_norm_mono (mul_nonneg (Nat.cast_nonneg _) t0) ?_ (resDecay_norm_sum _ layer)
  refine (mul_le_mul_of_nonneg_right hD.layers t0).trans_eq ?_
  ring

/-- (23.5) [eq:G44] for the modified inverses of §23.3 [sub:warm-lift-3]: with every power bounded
by `κ` and the constant of (23.1) [eq:localdiag] fixed, the pencil is invertible and has the decay
with parameter `C₀log u`; `C₀` does not depend on the mesh or on `b, B`. -/
theorem resid_decay (κ Cq : ℝ) (hκ : 0 ≤ κ) (hCq : 0 ≤ Cq) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (l : ℕ) [NeZero l] (u h E : ℝ) (Z q : Site l → ℝ) (nl : ℕ) (cg : Fin nl → CellGrid l)
    (D : Fin nl → Matrix (Site l) (Site l) ℂ) (ζ : Site l → ℂ), 2 ≤ u → RestartScale l u h E →
    PotForm (u ^ κ * h ^ 2) Z → SignedLayers h (u ^ κ) cg D → LocalDiag h Cq q →
    (∀ x, |(ζ x).re| ≤ u ^ κ * h ^ 2) → (∀ x, u ^ (-κ) * h ^ 2 ≤ (ζ x).im) →
      IsUnit (fieldPencil (respHam Z - residSum D q) E 1 ζ).det ∧
        ExpKernel h (C₀ * Real.log u) (fieldPencil (respHam Z - residSum D q) E 1 ζ)⁻¹ := by
  obtain ⟨C₁, hC₁, HQ⟩ := localDiag_form Cq (1 / 4) hCq (by norm_num)
  obtain ⟨c, C, hc, -, H⟩ := formConj_kernel
  obtain ⟨c', C', hc', hC', H'⟩ := formConj_kernel_sharp
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = min (min c c') 1 := ⟨_, rfl⟩
  have c0 : 0 < c₀ := hc₀ ▸ lt_min (lt_min hc hc') one_pos
  have c1 : c₀ ≤ 1 := hc₀ ▸ min_le_right _ _
  have cc : c₀ ≤ c := hc₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have cc' : c₀ ≤ c' := hc₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have lC : 0 ≤ Real.log (C₁ + 2) := Real.log_nonneg (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = 18 + 2 * κ + Real.log (C₁ + 2) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = (C₁ + 2) / c₀ + C' * (C₁ + 2) * M := ⟨_, rfl⟩
  have k1 : 0 ≤ (C₁ + 2) / c₀ := div_nonneg (by linarith) c0.le
  have k2 : 0 ≤ C' * (C₁ + 2) * M := mul_nonneg (mul_nonneg hC'.le (by linarith)) M0
  have K0 : 0 ≤ K₁ := by rw [hK₁]; exact add_nonneg k1 k2
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨4 * κ + 1 + K₁ / Real.log 2, by positivity, ?_⟩
  intro l _ u h E Z q nl cg D ζ hu hs hZ hD hq hre him
  obtain ⟨-, ⟨h0, h1⟩, hside, hlog, hE, hE4⟩ := id hs
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have L0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  obtain ⟨U, hU⟩ : ∃ U, U = u ^ κ := ⟨_, rfl⟩
  have U1 : 1 ≤ U := hU ▸ Real.one_le_rpow hu1 hκ
  have U0 : 0 < U := by linarith
  have eU : U = Real.exp (κ * Real.log u) := by
    rw [hU, Real.rpow_def_of_pos hu0, mul_comm]
  have eUi : u ^ (-κ) = U⁻¹ := by rw [Real.rpow_neg hu0.le, hU]
  rw [← hU] at hZ hD hre
  rw [eUi] at him
  obtain ⟨A, hA⟩ : ∃ A, A = U ^ 2 + C₁ + 1 := ⟨_, rfl⟩
  have UU : U ≤ U ^ 2 := le_self_pow₀ U1 two_ne_zero
  have U21 : 1 ≤ U ^ 2 := one_le_pow₀ U1
  have A1 : 1 ≤ A := by rw [hA]; linarith
  have A0 : 0 < A := by linarith
  have UA : U ≤ A := by rw [hA]; linarith
  have AC : A ≤ (C₁ + 2) * U ^ 2 := by
    rw [hA]
    have := mul_le_mul_of_nonneg_left U21 (by linarith : 0 ≤ C₁ + 1)
    linarith
  have h2 : 0 < h ^ 2 := pow_pos h0 2
  obtain ⟨κ', hκ'⟩ : ∃ k, k = A * h ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = U⁻¹ * h ^ 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ r, r = U / h := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s, s = c₀ * h / (U ^ 2 * A) := ⟨_, rfl⟩
  have κ0 : 0 < κ' := hκ' ▸ mul_pos A0 h2
  have a0 : 0 < a := ha ▸ mul_pos (inv_pos.2 U0) h2
  have aκ : a ≤ κ' := by
    rw [ha, hκ']
    exact mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ U1).trans A1) h2.le
  have den : 1 ≤ U ^ 2 * A := one_le_mul_of_one_le_of_one_le U21 A1
  have s0 : 0 ≤ s := hs' ▸ div_nonneg (mul_nonneg c0.le h0.le) (zero_le_one.trans den)
  have s1 : s ≤ 1 := by
    rw [hs', div_le_one (by linarith)]
    exact (mul_le_of_le_one_left h0.le c1).trans (h1.trans den)
  have ρ1 : 1 ≤ ρ := by
    rw [hρ, one_le_div h0]
    exact h1.trans U1
  have m2 : s * ρ * κ' = c₀ * a := by
    rw [hs', hρ, hκ', ha]
    field_simp
  have m1 : s * Real.sqrt κ' ≤ c₀ * a := by
    have : Real.sqrt κ' ≤ ρ * κ' := by
      have e : ρ * κ' = U * A * h := by rw [hρ, hκ']; field_simp
      have UA1 : 1 ≤ U ^ 2 * A := den
      rw [e, Real.sqrt_le_left (mul_nonneg (mul_nonneg U0.le A0.le) h0.le), hκ']
      have : A ≤ (U * A) ^ 2 := by
        calc A = 1 * A := (one_mul _).symm
          _ ≤ (U ^ 2 * A) * A := mul_le_mul_of_nonneg_right UA1 A0.le
          _ = (U * A) ^ 2 := by ring
      calc A * h ^ 2 ≤ (U * A) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right this h2.le
        _ = (U * A * h) ^ 2 := by ring
    calc s * Real.sqrt κ' ≤ s * (ρ * κ') := mul_le_mul_of_nonneg_left this s0
      _ = c₀ * a := by rw [← mul_assoc, m2]
  have w : ∀ {t}, c₀ ≤ t → c₀ * a ≤ t * a := fun ht => mul_le_mul_of_nonneg_right ht a0.le
  have hEκ : 4 - κ' ≤ E := by
    have : h ^ 2 ≤ κ' := hκ' ▸ le_mul_of_one_le_left h2.le A1
    linarith
  have Uκ : U * h ^ 2 ≤ κ' := hκ' ▸ mul_le_mul_of_nonneg_right UA h2.le
  have Z1 : PotForm κ' Z := resDecay_form_mono Uκ hZ
  have Z2 : PotForm κ' (fun x => -q x) := by
    refine resDecay_form_mono (κ := C₁ * h ^ 2) ?_ fun f => ?_
    · rw [hκ']
      refine mul_le_mul_of_nonneg_right ?_ h2.le
      rw [hA]; linarith
    · have := HQ l h q h0 h1 hside hq f
      simp only [neg_mul, Finset.sum_neg_distrib, abs_neg]
      refine this.trans_eq ?_
      rw [one_div_mul_eq_div]
  have Bs : RealSym (-(∑ j, D j)) := resDecay_realSym D hD.real
  have Bn : OpNormLe (-(∑ j, D j)) κ' := by
    have hb : 0 ≤ U * h ^ 2 := mul_nonneg U0.le h2.le
    have S : OpNormLe (∑ j, D j) κ' := by
      refine resDecay_norm_mono (mul_nonneg (Nat.cast_nonneg _) hb) ?_
        (resDecay_norm_sum D hD.norm)
      refine (mul_le_mul_of_nonneg_right hD.layers hb).trans ?_
      rw [hκ', show U * (U * h ^ 2) = U ^ 2 * h ^ 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ h2.le
      rw [hA]; linarith
    intro v
    simp only [neg_mulVec, Pi.neg_apply, norm_neg]
    exact S v
  have Br : ∀ x z, ρ < (Anderson2D.torusDist x z : ℝ) → (-(∑ j, D j)) x z = 0 := by
    intro x z hxz
    rw [Matrix.neg_apply, Matrix.sum_apply, Finset.sum_eq_zero fun j _ => ?_, neg_zero]
    refine hD.block j x z fun hcell => ?_
    have := hD.range j x z hcell
    rw [resDecay_dist] at this
    rw [hρ, div_lt_iff₀ h0, mul_comm] at hxz
    exact absurd hxz (not_lt.2 this)
  have re' : ∀ x, |(ζ x).re| ≤ κ' := fun x => (hre x).trans Uκ
  have im' : ∀ x, a ≤ (ζ x).im := fun x => ha ▸ him x
  have epencil : respHam Z - residSum D q =
      respHam (fun x => Z x + -q x) + -(∑ j, D j) := by
    have e1 : (diagonal fun x => (((Z x + -q x : ℝ)) : ℂ)) =
        (diagonal fun x => ((Z x : ℝ) : ℂ)) - diagonal fun x => ((q x : ℝ) : ℂ) := by
      rw [diagonal_sub]
      exact congrArg diagonal (funext fun x => by push_cast; ring)
    unfold respHam residSum
    rw [e1]
    abel
  rw [epencil]
  have V := (H l κ' a s ρ E a0 aκ s0 s1 ρ1 (m1.trans (w cc)) (m2.le.trans (w cc)) hEκ hE4 Z
    (fun x => -q x) _ Z1 Z2 Bs Bn Br ζ re' im').1
  have W := H' l κ' a s ρ E a0 aκ s0 s1 ρ1 (m1.trans (w cc')) (m2.le.trans (w cc')) hEκ hE4 Z
    (fun x => -q x) _ Z1 Z2 Bs Bn Br ζ re' im'
  refine ⟨V, ?_⟩
  -- the parameter `C₀ log u` absorbs the prefactor and the inverse rate
  have E1 := resDecay_absorb hu K0
  obtain ⟨T, hT⟩ : ∃ T, T = Real.exp (K₁ / Real.log 2 * Real.log u) := ⟨_, rfl⟩
  rw [← hT] at E1
  have eb : Real.exp ((4 * κ + 1 + K₁ / Real.log 2) * Real.log u) =
      T * Real.exp ((4 * κ + 1) * Real.log u) := by
    rw [hT, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have eu : u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
  have U3 : U ^ 3 * u ≤ Real.exp ((4 * κ + 1) * Real.log u) := by
    have e : U ^ 3 * u = Real.exp ((3 * κ + 1) * Real.log u) := by
      conv_lhs => rw [eU, eu]
      rw [Real.log_exp, ← Real.exp_natCast_mul, ← Real.exp_add]
      exact congrArg Real.exp (by push_cast; ring)
    rw [e]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) L0)
  have U4 : U ^ 4 ≤ Real.exp ((4 * κ + 1) * Real.log u) := by
    have e : U ^ 4 = Real.exp (4 * κ * Real.log u) := by
      rw [eU, ← Real.exp_natCast_mul]
      exact congrArg Real.exp (by push_cast; ring)
    rw [e]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) L0)
  have logA : Real.log A ≤ Real.log (C₁ + 2) + 2 * (κ * Real.log u) := by
    refine (Real.log_le_log A0 AC).trans_eq ?_
    rw [Real.log_mul (by linarith) (pow_pos U0 2).ne', Real.log_pow, eU, Real.log_exp]
    push_cast
    ring
  have logu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have factor : 1 + |Real.log κ'| + 1 / ((l : ℝ) ^ 2 * κ') ≤ M * u := by
    rw [hκ']
    refine (resDecay_log h0 h1 hside A1).trans ?_
    have t1 : κ * Real.log u ≤ κ * u := mul_le_mul_of_nonneg_left logu hκ
    have t2 : 2 + Real.log (C₁ + 2) ≤ (2 + Real.log (C₁ + 2)) * u :=
      le_mul_of_one_le_right (by linarith) hu1
    have t3 : M * u = (2 + Real.log (C₁ + 2)) * u + 2 * (κ * u) + 16 * u := by rw [hM]; ring
    linarith
  have ratio : κ' / a = A * U := by
    rw [hκ', ha]
    field_simp
  refine resDecay_kernel (q := s) (P := C' * (C₁ + 2) * M * (U ^ 3 * u)) ?_ ?_ fun x y => ?_
  · rw [eb]
    refine mul_le_mul ?_ U3 (mul_nonneg (pow_nonneg U0.le 3) hu0.le) (hT ▸ (Real.exp_pos _).le)
    exact le_trans (by rw [hK₁]; linarith) E1
  · rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _), eb, hs']
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have k3 : (C₁ + 2) / c₀ ≤ T := le_trans (by rw [hK₁]; linarith) E1
    rw [div_le_iff₀ c0] at k3
    have k4 : U ^ 2 * A ≤ c₀ * (T * Real.exp ((4 * κ + 1) * Real.log u)) := by
      calc U ^ 2 * A ≤ U ^ 2 * ((C₁ + 2) * U ^ 2) :=
            mul_le_mul_of_nonneg_left AC (sq_nonneg _)
        _ = (C₁ + 2) * U ^ 4 := by ring
        _ ≤ (T * c₀) * Real.exp ((4 * κ + 1) * Real.log u) :=
            mul_le_mul k3 U4 (pow_nonneg U0.le 4) (mul_nonneg (hT ▸ (Real.exp_pos _).le) c0.le)
        _ = _ := by ring
    calc h * (U ^ 2 * A) ≤ h * (c₀ * (T * Real.exp ((4 * κ + 1) * Real.log u))) :=
          mul_le_mul_of_nonneg_left k4 h0.le
      _ = _ := by ring
  · refine (W x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [ratio]
    have AU : A * U ≤ (C₁ + 2) * U ^ 3 := by
      refine (mul_le_mul_of_nonneg_right AC U0.le).trans_eq ?_
      ring
    have F0 : 0 ≤ 1 + |Real.log κ'| + 1 / ((l : ℝ) ^ 2 * κ') := by positivity
    calc C' * (A * U) * (1 + |Real.log κ'| + 1 / ((l : ℝ) ^ 2 * κ'))
        ≤ C' * ((C₁ + 2) * U ^ 3) * (M * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left AU hC'.le) factor F0
            (mul_nonneg hC'.le (mul_nonneg (by linarith) (pow_nonneg U0.le 3)))
      _ = _ := by ring

/-- The decay at the height `H = u⁷` of §23.4 [sub:warm-lift-4]: the rate `ϑ` in the scaled distance
is an absolute constant, because `H` is larger than the coefficient `u⁶` of (22.3) [eq:G29]. -/
theorem decay_high : ∃ C₀ ϑ : ℝ, 0 < C₀ ∧ 0 < ϑ ∧ ∀ (l : ℕ) [NeZero l] (u h a : ℝ) (Z : Site l → ℝ),
    2 ≤ u → RestartScale l u h 4 → PotForm (u ^ 6 * h ^ 2) Z → 0 ≤ a → a ≤ 1 → ∀ x y : Site l,
      ‖unitG 4 (stdHt h (u ^ 7) a) Z x y‖ ≤ u ^ C₀ * Real.exp (-(ϑ * (h * torusDist x y))) := by
  obtain ⟨c, C, hc, hC, H⟩ := formConj_kernel_sharp
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 + 24 * C / Real.log 2, min c 1, by positivity, lt_min hc one_pos, ?_⟩
  intro l _ u h a Z hu hs hZ ha ha1 x y
  obtain ⟨-, ⟨h0, h1⟩, hside, hlog, -⟩ := id hs
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h2 : 0 < h ^ 2 := pow_pos h0 2
  have u7 : 1 ≤ u ^ 7 := one_le_pow₀ hu1
  obtain ⟨k, hk⟩ : ∃ k, k = u ^ 7 * h ^ 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = min c 1 := ⟨_, rfl⟩
  have t0 : 0 < t := ht ▸ lt_min hc one_pos
  have t1 : t ≤ 1 := ht ▸ min_le_right _ _
  have tc : t ≤ c := ht ▸ min_le_left _ _
  have k0 : 0 < k := hk ▸ mul_pos (pow_pos hu0 7) h2
  have q0 : 0 ≤ t * h := mul_nonneg t0.le h0.le
  have q1 : t * h ≤ 1 := (mul_le_of_le_one_left h0.le t1).trans h1
  have sq : Real.sqrt k ≤ u ^ 7 * h := by
    rw [Real.sqrt_le_left (mul_nonneg (pow_pos hu0 7).le h0.le), hk, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ u7 two_ne_zero) h2.le
  have m1 : t * h * Real.sqrt k ≤ c * k := by
    calc t * h * Real.sqrt k ≤ t * h * (u ^ 7 * h) := mul_le_mul_of_nonneg_left sq q0
      _ = t * k := by rw [hk]; ring
      _ ≤ c * k := mul_le_mul_of_nonneg_right tc k0.le
  have m2 : t * h * 1 * k ≤ c * k := by
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right t0.le h1).trans tc) k0.le
  have Z1 : PotForm k Z := by
    refine resDecay_form_mono ?_ hZ
    rw [hk]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) h2.le
  have Z2 : PotForm k (fun _ : Site l => 0) :=
    edgeDefs_potForm_of_le fun _ => by rw [abs_zero]; exact k0.le
  have Bs : RealSym (0 : Matrix (Site l) (Site l) ℂ) :=
    ⟨isHermitian_zero, fun _ _ => Complex.zero_im⟩
  have Bn : OpNormLe (0 : Matrix (Site l) (Site l) ℂ) k := fun f => by
    simp only [zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  have re' : ∀ z : Site l, |(stdHt h (u ^ 7) a z).re| ≤ k := fun z => by
    have e : (stdHt h (u ^ 7) a z).re = -(h ^ 2 * a) := by
      unfold stdHt
      rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        Complex.ofReal_re, zero_sub, mul_neg]
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg h2.le ha), hk, mul_comm (u ^ 7)]
    exact mul_le_mul_of_nonneg_left (ha1.trans u7) h2.le
  have im' : ∀ z : Site l, k ≤ (stdHt h (u ^ 7) a z).im := fun z => by
    have e : (stdHt h (u ^ 7) a z).im = h ^ 2 * u ^ 7 := by
      unfold stdHt
      rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
        Complex.ofReal_im, sub_zero]
    rw [e, hk, mul_comm]
  have V := H l k k (t * h) 1 4 k0 le_rfl q0 q1 le_rfl m1 m2 (by linarith) le_rfl Z
    (fun _ => 0) 0 Z1 Z2 Bs Bn (fun x z _ => Matrix.zero_apply x z) (stdHt h (u ^ 7) a) re' im' x y
  simp only [add_zero] at V
  unfold unitG
  refine V.trans (mul_le_mul ?_ (le_of_eq ?_) (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _))
  · have factor : 1 + |Real.log k| + 1 / ((l : ℝ) ^ 2 * k) ≤ 24 * u := by
      rw [hk]
      refine (resDecay_log h0 h1 hside u7).trans ?_
      have : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
      rw [Real.log_pow]
      push_cast
      linarith
    have E1 := resDecay_absorb hu (K := 24 * C) (by positivity)
    rw [div_self k0.ne', mul_one, Real.rpow_add hu0, Real.rpow_one,
      Real.rpow_def_of_pos hu0, mul_comm (Real.log u)]
    refine (mul_le_mul_of_nonneg_left factor hC.le).trans ?_
    rw [show C * (24 * u) = u * (24 * C) by ring]
    exact mul_le_mul_of_nonneg_left E1 hu0.le
  · rw [← ht, resDecay_dist, mul_assoc]

end AndersonEdge
