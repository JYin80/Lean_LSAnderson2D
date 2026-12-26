module

public import AndersonEdge.Lift.WeightIn

/-!
# The weighted error of the lifted kernel

§23.4 [sub:warm-lift-4]: the matrix `D` of the comparison, (23.19) [eq:G58] with the exponent of the
losses independent of the order, the weighted series for the trial inverse, and the last field
adjustment.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

namespace LiftData

variable {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l')

/-- `Ḡ = PG'Pᵗ` of §23.4 [sub:warm-lift-4]. -/
def Gbar : Matrix (Site l) (Site l) ℂ := liftP P.a₀ * P.pen'⁻¹ * (liftP P.a₀)ᵀ

/-- `D = (F − PF'Pᵗ)(I − VḠ) + PF'(V' − PᵗVP)G'Pᵗ` of §23.4 [sub:warm-lift-4]. -/
def Dm : Matrix (Site l) (Site l) ℂ :=
  (P.F - liftP P.a₀ * P.F' * (liftP P.a₀)ᵀ) * (1 - P.V * P.Gbar) +
    liftP P.a₀ * P.F' * (P.V' - (liftP P.a₀)ᵀ * P.V * liftP P.a₀) * P.pen'⁻¹ * (liftP P.a₀)ᵀ

end LiftData

/-! ### The distance and the weights -/

section Weights

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least residue of the difference. -/
private lemma weightOut_cyc_eq (a b : ZMod l) :
    cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  unfold cyclicDist
  rw [← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · rw [h, ZMod.val_zero]
    simp
  · rfl

/-- The torus distance satisfies the triangle inequality. -/
private lemma weightOut_dist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b c : ZMod l, cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := fun a b c => by
    rw [weightOut_cyc_eq, weightOut_cyc_eq, weightOut_cyc_eq]
    have h1 := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
    rw [sub_add_sub_cancel] at h1
    exact h1.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  unfold torusDist
  omega

/-- The torus distance is symmetric. -/
private lemma weightOut_dist_comm {l : ℕ} (x y : Site l) : torusDist x y = torusDist y x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - y.1).val, min_comm (x.2 - y.2).val]

/-- The scaled distance `ρ` of a state in the torus distance. -/
private lemma weightOut_rho_def (d : RespData l) (x y : Site l) :
    d.rho x y = (torusDist x y : ℝ) * Real.sqrt d.h := by
  have e : Anderson2D.torusDist x y = torusDist x y := rfl
  unfold RespData.rho
  rw [e]

/-- `ρ ≥ 0`. -/
private lemma weightOut_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y := by
  rw [weightOut_rho_def]
  positivity

/-- The weights `(1 + ρ)^j` are submultiplicative, §23.4 [sub:warm-lift-4]. -/
private lemma weightOut_weight_le (d : RespData l) (j : ℕ) (x y z : Site l) :
    (1 + d.rho x z) ^ j ≤ (1 + d.rho x y) ^ j * (1 + d.rho y z) ^ j := by
  have h1 := weightOut_rho_nonneg d x y
  have h2 := weightOut_rho_nonneg d y z
  have h3 := weightOut_rho_nonneg d x z
  have h4 : d.rho x z ≤ d.rho x y + d.rho y z := by
    simp only [weightOut_rho_def]
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact_mod_cast weightOut_dist_triangle x y z
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by linarith) ?_ j
  nlinarith

/-- A product with the weight of order `j`, by the triangle inequality for the weights. -/
private lemma weightOut_mul_entry (d : RespData l) (j : ℕ)
    (A B : Matrix (Site l) (Site l) ℂ) (x y : Site l) :
    (1 + d.rho x y) ^ j * ‖(A * B) x y‖ ≤
      ∑ z, ((1 + d.rho x z) ^ j * ‖A x z‖) * ((1 + d.rho z y) ^ j * ‖B z y‖) := by
  have hw : ∀ a b : Site l, 0 ≤ (1 + d.rho a b) ^ j := fun a b =>
    pow_nonneg (by linarith [weightOut_rho_nonneg d a b]) _
  rw [Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw x y)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (weightOut_weight_le d j x z y) (by positivity)).trans_eq ?_
  ring

/-- The weighted maximum grows with the order. -/
private lemma weightOut_mono {d : RespData l} {j k : ℕ} (hjk : j ≤ k)
    {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : WMaxLe d k A t) : WMaxLe d j A t := fun x y =>
  (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [weightOut_rho_nonneg d x y]) hjk) (norm_nonneg _)).trans
      (h x y)

/-- The weighted maximum of a sum. -/
private lemma weightOut_add {d : RespData l} {j : ℕ}
    {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hA : WMaxLe d j A s) (hB : WMaxLe d j B t) :
    WMaxLe d j (A + B) (s + t) := fun x y => by
  have hw : 0 ≤ (1 + d.rho x y) ^ j := pow_nonneg (by linarith [weightOut_rho_nonneg d x y]) _
  rw [Matrix.add_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
  rw [mul_add]
  exact add_le_add (hA x y) (hB x y)

/-- The inverse series of §23.4 [sub:warm-lift-4] in the form without an inverse: if `M = MN + K`
and the weighted columns of `N` sum to at most `1/2`, then `|M|_{j,max} ≤ 2|K|_{j,max}`. -/
private lemma weightOut_absorb {d : RespData l} {j : ℕ}
    {M N K : Matrix (Site l) (Site l) ℂ} {t T : ℝ} (ht : t ≤ 1 / 2) (hM : M = M * N + K)
    (hN : WColLe d j N t) (hK : WMaxLe d j K T) : WMaxLe d j M (2 * T) := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : Site l × Site l => (1 + d.rho p.1 p.2) ^ j * ‖M p.1 p.2‖)
    ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + d.rho p.1 p.2) ^ j * ‖M p.1 p.2‖ := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ mul_nonneg
    (pow_nonneg (by linarith [weightOut_rho_nonneg d p.1 p.2]) _) (norm_nonneg _)
  have h1 : WMaxLe d j M s := fun x y => hs ▸ hp (x, y) (Finset.mem_univ _)
  have h2 := weightOut_add (weight_mul d j s0 h1 hN) hK p.1 p.2
  rw [← hM, ← hs] at h2
  have h3 := mul_le_mul_of_nonneg_left ht s0
  exact fun x y => (h1 x y).trans (by linarith)

/-- The first term of `D`, §23.4 [sub:warm-lift-4]: the weighted entries of `Δ(I − VK) + E` from the
weighted entries of `Δ`, the row masses of `V` and the weighted maxima of `K` and `E`. -/
private lemma weightOut_core {d : RespData l} {N : ℕ}
    {Δ V K E : Matrix (Site l) (Site l) ℂ} {χ : Site l → Site l → ℝ} {v g S e : ℝ} (hv : 0 ≤ v)
    (hg : 0 ≤ g) (hΔ : ∀ x z, (1 + d.rho x z) ^ N * ‖Δ x z‖ ≤ χ x z)
    (hV : ∀ z w, (1 + d.rho z w) ^ N * ‖V z w‖ ≤ v * ‖V z w‖) (hK : WMaxLe d N K g)
    (hS : ∀ x, ∑ z, (∑ w, ‖V z w‖) * χ x z ≤ S) (hE : WMaxLe d N E e) (x y : Site l) :
    (1 + d.rho x y) ^ N * ‖(Δ * (1 - V * K) + E) x y‖ ≤ χ x y + (S * (v * g) + e) := by
  have hw : ∀ a b : Site l, 0 ≤ (1 + d.rho a b) ^ N := fun a b =>
    pow_nonneg (by linarith [weightOut_rho_nonneg d a b]) _
  have hχ : ∀ x z, 0 ≤ χ x z := fun x z =>
    (mul_nonneg (hw x z) (norm_nonneg _)).trans (hΔ x z)
  have h1 : ∀ z, (1 + d.rho z y) ^ N * ‖(V * K) z y‖ ≤ (∑ w, ‖V z w‖) * (v * g) := fun z => by
    refine (weightOut_mul_entry d N V K z y).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => ?_
    refine (mul_le_mul (hV z w) (hK w y) (mul_nonneg (hw w y) (norm_nonneg _))
      (mul_nonneg hv (norm_nonneg _))).trans_eq ?_
    ring
  have h2 : (1 + d.rho x y) ^ N * ‖(Δ * (V * K)) x y‖ ≤ S * (v * g) := by
    refine (weightOut_mul_entry d N Δ (V * K) x y).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hS x) (mul_nonneg hv hg))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (mul_le_mul (hΔ x z) (h1 z) (mul_nonneg (hw z y) (norm_nonneg _)) (hχ x z)).trans_eq ?_
    ring
  have e1 : (Δ * (1 - V * K) + E) x y = Δ x y - (Δ * (V * K)) x y + E x y := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply]
  rw [e1]
  have h3 := mul_le_mul_of_nonneg_left ((norm_add_le (Δ x y - (Δ * (V * K)) x y) (E x y)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) (hw x y)
  linarith [hΔ x y, hE x y]

/-- The third line of (23.19) [eq:G58]: the weighted columns of `VD` from the entries of `D` with
four more powers of the weight, with nonzero denominators. -/
private lemma weightOut_column {d : RespData l} {j : ℕ}
    {V D : Matrix (Site l) (Site l) ℂ} {χ : Site l → Site l → ℝ} {v ξ S S' : ℝ} (hv : 0 ≤ v)
    (hξ : 0 ≤ ξ) (hχ : ∀ z y, 0 ≤ χ z y)
    (hV : ∀ z w, (1 + d.rho z w) ^ j * ‖V z w‖ ≤ v * ‖V z w‖) (hs : ∀ z w, ‖V z w‖ = ‖V w z‖)
    (hD : ∀ z y, (1 + d.rho z y) ^ (j + 4) * ‖D z y‖ ≤ χ z y + ξ)
    (hS : ∀ y, ∑ z, (∑ w, ‖V z w‖) * χ z y ≤ S)
    (hS' : ∀ y, ∑ z, (∑ w, ‖V z w‖) * ((1 + d.rho z y) ^ 4)⁻¹ ≤ S') :
    (∀ z y, 1 + d.rho z y ≠ 0) ∧ WColLe d j (V * D) (v * (S + ξ * S')) := by
  refine ⟨fun z y => ?_, fun y => ?_⟩
  · have := weightOut_rho_nonneg d z y
    positivity
  have hw : ∀ (a b : Site l) (k : ℕ), 1 ≤ (1 + d.rho a b) ^ k := fun a b k =>
    one_le_pow₀ (by linarith [weightOut_rho_nonneg d a b])
  have h1 : ∀ z, (1 + d.rho z y) ^ j * ‖D z y‖ ≤ χ z y + ξ * ((1 + d.rho z y) ^ 4)⁻¹ := by
    intro z
    have h4 := hw z y 4
    have h5 : 0 < (1 + d.rho z y) ^ 4 := by linarith
    have h6 := hD z y
    rw [pow_add] at h6
    have h7 : (1 + d.rho z y) ^ j * ‖D z y‖ ≤ (χ z y + ξ) * ((1 + d.rho z y) ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h5]
      linarith
    refine h7.trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_of_le_one_right (hχ z y) (inv_le_one_of_one_le₀ h4)) le_rfl
  have h2 : ∀ x, (1 + d.rho x y) ^ j * ‖(V * D) x y‖ ≤
      ∑ z, v * ‖V z x‖ * (χ z y + ξ * ((1 + d.rho z y) ^ 4)⁻¹) := fun x => by
    refine (weightOut_mul_entry d j V D x y).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [hs z x]
    exact mul_le_mul (hV x z) (h1 z)
      (mul_nonneg (zero_le_one.trans (hw z y j)) (norm_nonneg _)) (mul_nonneg hv (norm_nonneg _))
  refine (Finset.sum_le_sum fun x _ => h2 x).trans ?_
  rw [Finset.sum_comm]
  have h3 : ∀ z, ∑ x, v * ‖V z x‖ * (χ z y + ξ * ((1 + d.rho z y) ^ 4)⁻¹) =
      v * ((∑ w, ‖V z w‖) * χ z y + ξ * ((∑ w, ‖V z w‖) * ((1 + d.rho z y) ^ 4)⁻¹)) := fun z => by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl fun z _ => h3 z, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hS y) (mul_le_mul_of_nonneg_left (hS' y) hξ)) hv

end Weights

/-! ### Sums over the torus -/

section Sums

variable {l : ℕ} [NeZero l]

/-- `∑_{n < N} (1 + n/ℓ)^{−2} ≤ 1 + ℓ`, with nonzero denominators. -/
private lemma weightOut_line {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (N : ℕ) :
    (∀ n : ℕ, 1 + (n : ℝ) / ℓ ≠ 0) ∧
      ∑ n ∈ Finset.range N, ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ ≤ 1 + ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun n => by positivity, ?_⟩
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ ≤
      1 + ℓ - ℓ ^ 2 / (ℓ + N) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_one]
      have : ℓ ^ 2 / (ℓ + ((0 : ℕ) : ℝ)) = ℓ := by
        rw [Nat.cast_zero, add_zero]
        field_simp
      rw [this]
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have a0 : 0 < ℓ + n := by positivity
      have e : ((1 + ((n + 1 : ℕ) : ℝ) / ℓ) ^ 2)⁻¹ = ℓ ^ 2 / (ℓ + n + 1) ^ 2 := by
        push_cast
        field_simp
        ring
      have s : ℓ ^ 2 / (ℓ + n + 1) ^ 2 + ℓ ^ 2 / (ℓ + n + 1) ≤ ℓ ^ 2 / (ℓ + n) := by
        have e2 : ℓ ^ 2 / (ℓ + n + 1) ^ 2 + ℓ ^ 2 / (ℓ + n + 1) =
            ℓ ^ 2 * (ℓ + n + 2) / (ℓ + n + 1) ^ 2 := by
          field_simp
          ring
        rw [e2, div_le_div_iff₀ (by positivity) a0]
        nlinarith [sq_nonneg ℓ]
      have e3 : ℓ + ((n + 1 : ℕ) : ℝ) = ℓ + n + 1 := by
        push_cast
        ring
      rw [e, e3]
      linarith
  cases N with
  | zero =>
    rw [Finset.sum_range_zero]
    linarith
  | succ n =>
    refine (key n).trans (sub_le_self _ ?_)
    positivity

/-- The sum of `(1 + dist/ℓ)^{−2}` over a circle is at most `4ℓ`, with nonzero denominators. -/
private lemma weightOut_cycle {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : ZMod l) :
    (∀ t : ZMod l, 1 + (cyclicDist x t : ℝ) / ℓ ≠ 0) ∧
      ∑ t : ZMod l, ((1 + (cyclicDist x t : ℝ) / ℓ) ^ 2)⁻¹ ≤ 4 * ℓ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun t => by positivity, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ => ((1 + (n : ℝ) / ℓ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have f0 : ∀ n, 0 ≤ f n := fun n => by
    rw [hf]
    exact inv_nonneg.2 (sq_nonneg _)
  have line : ∑ t : ZMod l, f t.val ≤ 1 + ℓ := by
    have h1 : ∑ t : ZMod l, f t.val = ∑ n ∈ Finset.univ.image (ZMod.val : ZMod l → ℕ), f n := by
      rw [Finset.sum_image fun a _ b _ h => ZMod.val_injective l h]
    have h2 : Finset.univ.image (ZMod.val : ZMod l → ℕ) ⊆ Finset.range l := fun n hn => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_range.2 (ZMod.val_lt t)
    rw [h1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun n _ _ => f0 n).trans ?_
    rw [hf]
    exact (weightOut_line hℓ l).2
  have split : ∀ t : ZMod l, f (cyclicDist x t) ≤ f (x - t).val + f (t - x).val := fun t => by
    unfold cyclicDist
    rcases min_choice (x - t).val (t - x).val with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (f0 _)
    · exact le_add_of_nonneg_left (f0 _)
  have h2 := (Equiv.subLeft x).sum_comp fun t : ZMod l => f t.val
  have h3 := (Equiv.subRight x).sum_comp fun t : ZMod l => f t.val
  simp only [Equiv.subLeft_apply, Equiv.subRight_apply] at h2 h3
  have h4 := Finset.sum_le_sum (s := Finset.univ) fun t _ => split t
  rw [Finset.sum_add_distrib, h2, h3] at h4
  have e : ∑ t : ZMod l, ((1 + (cyclicDist x t : ℝ) / ℓ) ^ 2)⁻¹ = ∑ t, f (cyclicDist x t) := by
    rw [hf]
  rw [e]
  linarith

/-- The sum of `(1 + dist/ℓ)^{−4}` over the torus is at most `16ℓ²`, with nonzero
denominators. -/
private lemma weightOut_torus {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (x : Site l) :
    (∀ z : Site l, 1 + (torusDist x z : ℝ) / ℓ ≠ 0) ∧
      ∑ z : Site l, ((1 + (torusDist x z : ℝ) / ℓ) ^ 4)⁻¹ ≤ 16 * ℓ ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨fun z => by positivity, ?_⟩
  have h1 : ∀ z : Site l, ((1 + (torusDist x z : ℝ) / ℓ) ^ 4)⁻¹ ≤
      ((1 + (cyclicDist x.1 z.1 : ℝ) / ℓ) ^ 2)⁻¹ *
        ((1 + (cyclicDist x.2 z.2 : ℝ) / ℓ) ^ 2)⁻¹ := fun z => by
    have a1 : (cyclicDist x.1 z.1 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_left _ _)
    have a2 : (cyclicDist x.2 z.2 : ℝ) ≤ torusDist x z := Nat.cast_le.2 (le_max_right _ _)
    have e : (1 + (torusDist x z : ℝ) / ℓ) ^ 4 =
        (1 + (torusDist x z : ℝ) / ℓ) ^ 2 * (1 + (torusDist x z : ℝ) / ℓ) ^ 2 := by ring
    rw [← mul_inv, e]
    refine inv_anti₀ (by positivity) (mul_le_mul
      (pow_le_pow_left₀ (by positivity) ?_ 2) (pow_le_pow_left₀ (by positivity) ?_ 2)
      (by positivity) (by positivity))
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right a1 hℓ0.le)
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right a2 hℓ0.le)
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  refine (mul_le_mul (weightOut_cycle hℓ x.1).2 (weightOut_cycle hℓ x.2).2
    (Finset.sum_nonneg fun _ _ => inv_nonneg.2 (sq_nonneg _)) (by linarith)).trans_eq (by ring)

/-- The sum of the exponential decay at the scaled rate `θ`, in the normalization `h²#`. -/
private lemma weightOut_exp_sum {h θ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hθ : 0 < θ) (x : Site l) :
    h ^ 2 * ∑ z, Real.exp (-(θ * (h * torusDist x z))) ≤ 16 * (1 + 4 / θ) ^ 4 := by
  have hs := (weightOut_torus (ℓ := 1 / h) (by rwa [le_div_iff₀ hh, one_mul]) x).2
  have term : ∀ z, Real.exp (-(θ * (h * torusDist x z))) ≤
      (1 + 4 / θ) ^ 4 * ((1 + (torusDist x z : ℝ) / (1 / h)) ^ 4)⁻¹ := fun z => by
    have e : (torusDist x z : ℝ) / (1 / h) = h * torusDist x z := by
      rw [div_div_eq_mul_div, div_one, mul_comm]
    have r0 : 0 ≤ h * (torusDist x z : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg _)
    rw [e]
    obtain ⟨r, hr⟩ : ∃ r, r = h * (torusDist x z : ℝ) := ⟨_, rfl⟩
    rw [← hr] at r0 ⊢
    have a : 1 + r ≤ (1 + 4 / θ) * Real.exp (θ * r / 4) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (θ * r / 4))
        (by positivity))
      have e2 : (1 + 4 / θ) * (θ * r / 4 + 1) = θ * r / 4 + 1 + r + 4 / θ := by
        field_simp
        ring
      rw [e2]
      have h2 : 0 ≤ θ * r / 4 := by positivity
      have h3 : 0 ≤ 4 / θ := by positivity
      linarith
    have a4 := pow_le_pow_left₀ (by linarith) a 4
    rw [mul_pow, ← Real.exp_natCast_mul] at a4
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _)]
    refine a4.trans_eq ?_
    rw [mul_comm]
    congr 2
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => term z) (sq_nonneg h)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity))
    (sq_nonneg h)).trans_eq ?_
  field_simp

omit [NeZero l] in
/-- Moving a coordinate by `i` steps moves it by at most `i`. -/
private lemma weightOut_cyc_shift (s : ZMod l) (i : ℕ) : cyclicDist s (s + (i : ZMod l)) ≤ i := by
  unfold cyclicDist
  refine (min_le_right _ _).trans ?_
  rw [add_sub_cancel_left, ZMod.val_natCast]
  exact Nat.mod_le _ _

/-- A density with mass at most `M` in every square of scaled side at most one, summed against a
kernel that changes by a factor at most `C` over a unit distance: averaging over the squares. -/
private lemma weightOut_avg {f k : Site l → ℝ} (hf : ∀ z, 0 ≤ f z) (hk : ∀ z, 0 ≤ k z)
    {h M C T : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hl : 1 ≤ h * l) (hC0 : 0 ≤ C)
    (hM : ∀ (v : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ z ∈ Packet.latBox v m m, f z ≤ M)
    (hC : ∀ a z, h * torusDist a z ≤ 1 → k z ≤ C * k a) (hT : h ^ 2 * ∑ z, k z ≤ T) :
    ∑ z, f z * k z ≤ 4 * C * M * T := by
  obtain ⟨m, hmd⟩ : ∃ m, m = ⌊1 / h⌋₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m :=
    hmd ▸ Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hh, one_mul]; exact h1)
  have hmh : (m : ℝ) ≤ 1 / h := hmd ▸ Nat.floor_le (by positivity)
  have hhm : h * m ≤ 1 := by rwa [le_div_iff₀ hh, mul_comm] at hmh
  have hml : m ≤ l := by
    have : (m : ℝ) ≤ l := hmh.trans (by rw [div_le_iff₀ hh, mul_comm]; exact hl)
    exact_mod_cast this
  have hhalf : 1 ≤ 2 * (h * m) := by
    have h2 : 1 / h < m + 1 := hmd ▸ Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hh] at h2
    have h3 : h ≤ h * m := le_mul_of_one_le_right hh.le (by exact_mod_cast hm1)
    linear_combination h2 + h3
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun z _ => hf z).trans (hM 0 m hm1 hml hhm)
  have hbox : ∀ (a : Site l) (F : Site l → ℝ), ∑ y ∈ Packet.latBox a m m, F y =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F (a + ((i : ZMod l), (j : ZMod l))) := by
    intro a F
    unfold Packet.latBox
    rw [Finset.sum_image, Finset.sum_product]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Prod.add_def]
    · intro p hp p' hp' hpp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hp'
      have cast : ∀ i j : ℕ, i < m → j < m → (i : ZMod l) = j → i = j := fun i j hi hj e => by
        have := congrArg ZMod.val e
        rwa [ZMod.val_natCast_of_lt (hi.trans_le hml), ZMod.val_natCast_of_lt (hj.trans_le hml)]
          at this
      exact Prod.ext (cast _ _ hp.1 hp'.1 (add_left_cancel (congrArg Prod.fst hpp)))
        (cast _ _ hp.2 hp'.2 (add_left_cancel (congrArg Prod.snd hpp)))
  have shift : ∀ (e : Site l) (F : Site l → ℝ), ∑ a, F (a + e) = ∑ a, F a := fun e F =>
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ => rfl
  have avg : ∑ a : Site l, ∑ z ∈ Packet.latBox a m m, f z * k z =
      (m : ℝ) ^ 2 * ∑ z, f z * k z := by
    simp only [hbox]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Site l)))]
    simp only [shift _ fun a => f a * k a, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have near : ∀ a : Site l, ∀ z ∈ Packet.latBox a m m, h * torusDist a z ≤ 1 := by
    intro a z hz
    unfold Packet.latBox at hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h2 : torusDist a (a.1 + (p.1 : ZMod l), a.2 + (p.2 : ZMod l)) ≤ m :=
      max_le ((weightOut_cyc_shift a.1 p.1).trans hp.1.le)
        ((weightOut_cyc_shift a.2 p.2).trans hp.2.le)
    have h3 : (torusDist a (a.1 + (p.1 : ZMod l), a.2 + (p.2 : ZMod l)) : ℝ) ≤ m := by
      exact_mod_cast h2
    exact (mul_le_mul_of_nonneg_left h3 hh.le).trans hhm
  have loc : ∀ a : Site l, ∑ z ∈ Packet.latBox a m m, f z * k z ≤ M * (C * k a) := fun a => by
    refine (Finset.sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_left (hC a z (near a z hz)) (hf z)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hM a m hm1 hml hhm) (mul_nonneg hC0 (hk a))
  have key : (m : ℝ) ^ 2 * ∑ z, f z * k z ≤ M * C * ∑ z, k z := by
    rw [← avg]
    refine (Finset.sum_le_sum fun a _ => loc a).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hS : 0 ≤ ∑ z, f z * k z := Finset.sum_nonneg fun z _ => mul_nonneg (hf z) (hk z)
  have h4 : 1 ≤ (2 * (h * m)) ^ 2 := one_le_pow₀ hhalf
  calc ∑ z, f z * k z ≤ (2 * (h * m)) ^ 2 * ∑ z, f z * k z := le_mul_of_one_le_left hS h4
    _ = 4 * h ^ 2 * ((m : ℝ) ^ 2 * ∑ z, f z * k z) := by ring
    _ ≤ 4 * h ^ 2 * (M * C * ∑ z, k z) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = 4 * C * M * (h ^ 2 * ∑ z, k z) := by ring
    _ ≤ 4 * C * M * T := mul_le_mul_of_nonneg_left hT (by positivity)

/-- The sum over unit squares against an exponential decay. -/
private lemma weightOut_avg_exp {f : Site l → ℝ} (hf : ∀ z, 0 ≤ f z) {h M θ : ℝ} (hh : 0 < h)
    (h1 : h ≤ 1) (hl : 1 ≤ h * l) (hθ : 0 < θ)
    (hM : ∀ (v : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ z ∈ Packet.latBox v m m, f z ≤ M) (x : Site l) :
    ∑ z, f z * Real.exp (-(θ * (h * torusDist x z))) ≤
      4 * Real.exp θ * M * (16 * (1 + 4 / θ) ^ 4) := by
  refine weightOut_avg hf (fun z => (Real.exp_pos _).le) hh h1 hl (Real.exp_pos _).le hM
    (fun a z haz => ?_) (weightOut_exp_sum hh h1 hθ x)
  rw [← Real.exp_add, Real.exp_le_exp]
  have h2 : (torusDist x a : ℝ) ≤ torusDist x z + torusDist a z := by
    have h3 := weightOut_dist_triangle x z a
    rw [weightOut_dist_comm z a] at h3
    exact_mod_cast h3
  have h3 := mul_le_mul_of_nonneg_left h2 hh.le
  have h4 := mul_le_mul_of_nonneg_left
    (by linarith : h * (torusDist x a : ℝ) ≤ h * torusDist x z + 1) hθ.le
  linarith

/-- The sum over unit squares against `(1 + ρ)^{−4}`, §23.4 [sub:warm-lift-4], with
`ρ = r/ℓ₀`: the cost is a constant times `ℓ₀²`, and the
denominators are not zero. -/
private lemma weightOut_avg_poly {f : Site l → ℝ} (hf : ∀ z, 0 ≤ f z) {h M ℓ₀ : ℝ} (hh : 0 < h)
    (h1 : h ≤ 1) (hl : 1 ≤ h * l) (hℓ : 1 ≤ ℓ₀)
    (hM : ∀ (v : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ z ∈ Packet.latBox v m m, f z ≤ M) (y : Site l) :
    (∀ z : Site l, 1 + h * torusDist z y / ℓ₀ ≠ 0) ∧
      ∑ z, f z * ((1 + h * torusDist z y / ℓ₀) ^ 4)⁻¹ ≤ 1024 * M * ℓ₀ ^ 2 := by
  have hℓ0 : 0 < ℓ₀ := by linarith
  have pos : ∀ z : Site l, 0 ≤ h * torusDist z y / ℓ₀ := fun z => by positivity
  refine ⟨fun z => by positivity, ?_⟩
  have hT : h ^ 2 * ∑ z : Site l, ((1 + h * torusDist z y / ℓ₀) ^ 4)⁻¹ ≤ 16 * ℓ₀ ^ 2 := by
    have hs := (weightOut_torus (ℓ := ℓ₀ / h)
      (by rw [le_div_iff₀ hh]; linarith) y).2
    have e : ∀ z : Site l, ((1 + h * torusDist z y / ℓ₀) ^ 4)⁻¹ =
        ((1 + (torusDist y z : ℝ) / (ℓ₀ / h)) ^ 4)⁻¹ := fun z => by
      rw [weightOut_dist_comm z y, div_div_eq_mul_div, mul_comm h]
    rw [Finset.sum_congr rfl fun z _ => e z]
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg h)).trans_eq ?_
    field_simp
  refine (weightOut_avg (C := 16) hf (fun z => inv_nonneg.2 (by positivity)) hh h1 hl (by norm_num)
    hM (fun a z haz => ?_) hT).trans_eq (by ring)
  have h2 : (torusDist a y : ℝ) ≤ torusDist a z + torusDist z y := by
    exact_mod_cast weightOut_dist_triangle a z y
  have h3 : h * (torusDist a y : ℝ) / ℓ₀ ≤ 1 + h * torusDist z y / ℓ₀ := by
    rw [div_le_iff₀ hℓ0, add_mul, div_mul_cancel₀ _ hℓ0.ne', one_mul]
    linarith [mul_le_mul_of_nonneg_left h2 hh.le]
  have h4 : (1 + h * (torusDist a y : ℝ) / ℓ₀) ^ 4 ≤
      16 * (1 + h * torusDist z y / ℓ₀) ^ 4 := by
    have h5 := pow_le_pow_left₀ (by linarith [pos a])
      (by linarith [pos z] : 1 + h * (torusDist a y : ℝ) / ℓ₀ ≤
        2 * (1 + h * torusDist z y / ℓ₀)) 4
    refine h5.trans_eq ?_
    ring
  have p1 : 0 < (1 + h * (torusDist a y : ℝ) / ℓ₀) ^ 4 := pow_pos (by linarith [pos a]) 4
  have p2 : 0 < (1 + h * (torusDist z y : ℝ) / ℓ₀) ^ 4 := pow_pos (by linarith [pos z]) 4
  rw [← div_eq_mul_inv, le_div_iff₀ p1, inv_mul_le_iff₀ p2]
  linarith

/-- A strip of points at distance at most `n` lies in an arc of `2n + 1` points. -/
private lemma weightOut_cyc_arc {a b : ZMod l} {n : ℕ} (h : cyclicDist a b ≤ n) :
    ∃ i < 2 * n + 1, a = b - (n : ZMod l) + (i : ZMod l) := by
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h | h
  · refine ⟨n + (a - b).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  · refine ⟨n - (b - a).val, by omega, ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    ring

/-- The strip: the mass of a density within scaled distance `ρ` of a site. -/
private lemma weightOut_mass_strip {f : Site l → ℝ} (hf : ∀ z, 0 ≤ f z) {h R ρ σ : ℝ} (hh : 0 < h)
    (hl : 1 ≤ h * l) (hρ : 0 ≤ ρ) (hσ : 2 * ρ + h ≤ σ) (h1 : σ ≤ 1) (hR : 0 ≤ R)
    (hM : ∀ (v : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ z ∈ Packet.latBox v m m, f z ≤ R * (h * m)) (y : Site l) :
    ∑ w, (if h * torusDist w y ≤ ρ then f w else 0) ≤ R * σ := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊ρ / h⌋₊ := ⟨_, rfl⟩
  have hnρ : h * n ≤ ρ := by
    have := hn ▸ Nat.floor_le (div_nonneg hρ hh.le)
    rwa [le_div_iff₀ hh, mul_comm] at this
  have hside : h * ((2 * n + 1 : ℕ) : ℝ) ≤ σ := by
    push_cast
    linarith
  have hml : 2 * n + 1 ≤ l := by
    have : ((2 * n + 1 : ℕ) : ℝ) ≤ l :=
      le_of_mul_le_mul_left (hside.trans (h1.trans hl)) hh
    exact_mod_cast this
  rw [← Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hf z)
    ((hM (y - ((n : ZMod l), (n : ZMod l))) (2 * n + 1) (by omega) hml (hside.trans h1)).trans
      (mul_le_mul_of_nonneg_left hside hR))
  intro w hw
  have hd : torusDist w y ≤ n := by
    rw [hn]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hh, mul_comm]
    exact (Finset.mem_filter.1 hw).2
  obtain ⟨i, hi, ei⟩ := weightOut_cyc_arc ((le_max_left _ _).trans hd)
  obtain ⟨j, hj, ej⟩ := weightOut_cyc_arc ((le_max_right _ _).trans hd)
  unfold Packet.latBox
  exact Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2
    ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩, Prod.ext ei.symm ej.symm⟩

end Sums

/-! ### The data at one point -/

section Data

variable {l l' : ℕ} [NeZero l] [NeZero l']

/-- The tolerance of the map is at most `1/2`. -/
private lemma weightOut_tol {P : LiftData l l'} {c : LiftPar} {b B : ℝ} (hP : P.Grid c b B)
    (hu : 16 ≤ P.u) (hB : 1 ≤ B) : P.η ≤ 1 / 2 := by
  refine hP.tol.trans ?_
  have h1 : P.u ^ (-B) ≤ P.u ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at h1
  have h2 : P.u⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hu
  linarith

omit [NeZero l] in
/-- The entries of `P M Pᵗ` are those of `M` at the images. -/
private lemma weightOut_lift_entry (a₀ : ZMod l → ZMod l') (M : Matrix (Site l') (Site l') ℂ)
    (x y : Site l) : (liftP a₀ * M * (liftP a₀)ᵀ) x y = M (fibreSite a₀ x) (fibreSite a₀ y) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, liftP, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [NeZero l] in
/-- The primed root: `|ν'| ≤ 3u/2`, `Im ν' ≥ y₋/2`. -/
private lemma weightOut_root {P : LiftData l l'} {c : LiftPar} (hP : P.Host c) (b : Site l') :
    ‖P.ν b‖ ≤ 3 / 2 * P.u ∧ c.ym / 2 ≤ (P.ν b).im ∧ c.ym ≤ P.u := by
  have h1 := norm_le_norm_add_norm_sub' (P.ν b) P.m
  have h2 := (hP.near.2.2 b).trans hP.near.2.1
  have h3 := hP.center.2.2
  have h4 := (Complex.abs_im_le_norm P.m).trans h3
  have h5 := (Complex.abs_im_le_norm (P.ν b - P.m)).trans h2
  have h6 := (le_abs_self _).trans h4
  have h7 := hP.center.1
  rw [Complex.sub_im] at h5
  have h8 := (abs_le.1 h5).1
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The absolute values of `V` are symmetric. -/
private lemma weightOut_V_symm {P : LiftData l l'} {c : LiftPar} {b B : ℝ} (hP : P.Grid c b B)
    (hη : P.η ≤ 1 / 2) (hH : P.Host c) (x y : Site l) : ‖P.V x y‖ = ‖P.V y x‖ := by
  have hD := (lift_layers hP.map hη hH.layers).real
  have hsum : ‖P.resid x y‖ = ‖P.resid y x‖ := by
    have h1 : star (P.resid y x) = P.resid x y := by
      unfold LiftData.resid residSum
      rw [Matrix.add_apply, Matrix.add_apply, star_add, Matrix.sum_apply, Matrix.sum_apply,
        star_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact Finset.sum_congr rfl fun j _ => (hD j).1.apply x y
      · by_cases hxy : x = y
        · subst hxy
          rw [diagonal_apply_eq]
          exact Complex.conj_ofReal _
        · rw [diagonal_apply_ne _ hxy, diagonal_apply_ne _ (Ne.symm hxy), star_zero]
    rw [← h1, norm_star]
  by_cases hxy : x = y
  · rw [hxy]
  · unfold LiftData.V
    rw [Matrix.add_apply, Matrix.add_apply, diagonal_apply_ne _ hxy,
      diagonal_apply_ne _ (Ne.symm hxy), add_zero, add_zero, Matrix.neg_apply,
      Matrix.neg_apply, norm_neg, norm_neg, hsum]

/-- The entries of `V' − PᵗVP` are at most `16u⁷u^{−B}(h')²`, by the counts of the fibers. -/
private lemma weightOut_count {P : LiftData l l'} {c : LiftPar} {b B : ℝ} (hP : P.Grid c b B)
    (hH : P.Host c) (hu : 2 ≤ P.u) (a : Site l') :
    ‖((P.h' ^ 2 - P.h ^ 2 * fibreCard P.a₀ a : ℝ) : ℂ) *
        (((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν a)‖ ≤
      16 * (P.u ^ 7 * P.u ^ (-B)) * P.h' ^ 2 := by
  have hu0 : 0 < P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hb0 : 0 ≤ liftBw P.u := div_nonneg (Real.exp_pos _).le hu0.le
  have hb1 : liftBw P.u ≤ 1 / P.u := by
    refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 ?_) hu0.le
    linarith [Real.log_nonneg hu1]
  have u7 : P.u ≤ P.u ^ 7 := le_self_pow₀ hu1 (by norm_num)
  have hbν : liftBw P.u * ‖P.ν a‖ ≤ P.u ^ 7 := by
    refine (mul_le_mul hb1 (weightOut_root hH a).1 (norm_nonneg _) (by positivity)).trans ?_
    have e : 1 / P.u * (3 / 2 * P.u) = 3 / 2 := by field_simp
    linarith
  have h1 : ‖((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν a‖ ≤ 2 * P.u ^ 7 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hu0.le _), Real.norm_of_nonneg hb0]
    linarith
  have h2 : |P.h' ^ 2 - P.h ^ 2 * fibreCard P.a₀ a| ≤ 8 * P.u ^ (-B) * P.h' ^ 2 := by
    rw [abs_sub_comm]
    exact (hP.map.count a).trans (mul_le_mul_of_nonneg_right hP.tol (sq_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul h2 h1 (norm_nonneg _) ((abs_nonneg _).trans h2)).trans_eq ?_
  ring

/-- The event (23.4) [eq:G43] at accuracy `u^{−D}` implies it at any smaller exponent. -/
private lemma weightOut_ok_mono {P : LiftData l l'} {c : LiftPar} {b B D D' : ℝ} (hD : D' ≤ D)
    (hu : 1 ≤ P.u) (h : P.Ok c b B D) : P.Ok c b B D' := by
  have hε : P.u ^ (-D) ≤ P.u ^ (-D') := Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  exact ⟨h.grid, ⟨h.close.form, h.close.form', ⟨fun x => (h.close.entries.diag x).trans hε,
    fun x y => (h.close.entries.im x y).trans hε,
    fun x y hxy => (h.close.entries.off x y hxy).trans hε⟩⟩, h.host⟩

/-- A state of size `u` with the width `β_w` of §23 [sec:warm-lift] has `ℓ = u^{31}/h`. -/
private lemma weightOut_state {u h : ℝ} (hu : 0 < u) (hh : 0 < h) {d : RespData l} (hm : d.m = u)
    (hβ : d.β = warmBeta u h) :
    d.h = (h / u ^ 31) ^ 2 ∧ ∀ x y, d.rho x y = h * (torusDist x y : ℝ) / u ^ 31 := by
  have hexp : Real.exp (-(60 * Real.log u)) = (u ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log hu]
  have h1 : d.h = (h / u ^ 31) ^ 2 := by
    unfold RespData.h
    rw [hβ, hm]
    unfold warmBeta
    rw [hexp]
    field_simp
  refine ⟨h1, fun x y => ?_⟩
  rw [weightOut_rho_def, h1, Real.sqrt_sq (by positivity)]
  ring

/-- The scaled distance of the physical state: `ρ = r/u^{31}`, since `hℓ = u^{31}`. -/
private lemma weightOut_dat_rho {P : LiftData l l'} (hu : 1 ≤ P.u) (hh : 0 < P.h) (x y : Site l) :
    P.dat.rho x y = P.h * (torusDist x y : ℝ) / P.u ^ 31 := by
  have hm : P.dat.m = P.u := by
    unfold LiftData.dat stateData'
    exact one_div_one_div _
  have hβ : P.dat.β = warmBeta P.u P.h := by
    unfold LiftData.dat stateData'
    exact (point_scale (l := l) hu hh).2.1.symm
  exact (weightOut_state (by linarith) hh hm hβ).2 x y

/-- A weight of a fixed order is at most an exponential with a small rate, §23.4
[sub:warm-lift-4]. -/
private lemma weightOut_weight_exp {P : LiftData l l'} (hu : 1 ≤ P.u) (hh : 0 < P.h) {k : ℕ}
    {θ : ℝ} (hk : (k : ℝ) ≤ θ * P.u ^ 31) (x y : Site l) :
    (1 + P.dat.rho x y) ^ k ≤ Real.exp (θ * (P.h * torusDist x y)) := by
  have hρ := weightOut_rho_nonneg P.dat x y
  refine (pow_le_pow_left₀ (by linarith)
    (by linarith [Real.add_one_le_exp (P.dat.rho x y)] :
      1 + P.dat.rho x y ≤ Real.exp (P.dat.rho x y)) k).trans ?_
  have hu31 : 0 < P.u ^ 31 := pow_pos (by linarith) 31
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, weightOut_dat_rho hu hh, mul_div_assoc',
    div_le_iff₀ hu31]
  have h3 : 0 ≤ P.h * (torusDist x y : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hk h3]

/-- `(3 + log u)^k ≤ u` for large `u`: the weight of a fixed order across the range `O(ℓ)`. -/
private lemma weightOut_log (k : ℕ) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → (3 + Real.log u) ^ k ≤ u := by
  obtain ⟨u₀, h⟩ := Filter.eventually_atTop.1 ((Real.isLittleO_pow_log_id_atTop (n := k)).bound
    (show (0 : ℝ) < 1 / 2 ^ k by positivity))
  refine ⟨max u₀ (Real.exp 3), fun u hu => ?_⟩
  have h3 := (le_max_right _ _).trans hu
  have u0 : 0 < u := (Real.exp_pos 3).trans_le h3
  have hl : 3 ≤ Real.log u := (Real.le_log_iff_exp_le u0).2 h3
  have h1 := h u ((le_max_left _ _).trans hu)
  rw [id, Real.norm_of_nonneg (pow_nonneg (by linarith) k), Real.norm_of_nonneg u0.le,
    one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h1
  refine (pow_le_pow_left₀ (by linarith) (by linarith : 3 + Real.log u ≤ Real.log u * 2) k).trans ?_
  rwa [mul_pow]

/-- The weights cost at most `u` across `V`, since the scaled diameter of the lifted cells is
`O(u^{31}(1 + log u))`, §23.4 [sub:warm-lift-4]. -/
private lemma weightOut_cross {P : LiftData l l'} {c : LiftPar} {b B : ℝ} (hg : P.Grid c b B)
    (hH : P.Host c) (hη : P.η ≤ 1 / 2) (hu : 1 ≤ P.u)
    (hr : ∀ (i : Fin P.nl) (x y : Site l'), (P.cg i).cell x = (P.cg i).cell y →
      P.h' * torusDist x y ≤ P.u ^ 31 * (1 + Real.log P.u)) {k : ℕ}
    (hk : (3 + Real.log P.u) ^ k ≤ P.u) (z w : Site l) :
    (1 + P.dat.rho z w) ^ k * ‖P.V z w‖ ≤ P.u * ‖P.V z w‖ := by
  have hu0 : 0 < P.u := by linarith
  have hlog : 0 ≤ Real.log P.u := Real.log_nonneg hu
  have hu31 : 1 ≤ P.u ^ 31 := one_le_pow₀ hu
  by_cases h0 : P.V z w = 0
  · rw [h0, norm_zero, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hnear : P.h * (torusDist z w : ℝ) ≤ P.u ^ 31 * (2 + Real.log P.u) := by
    by_cases hzw : z = w
    · have e : torusDist z w = 0 := by
        rw [hzw]
        simp [torusDist, cyclicDist]
      rw [e, Nat.cast_zero, mul_zero]
      exact mul_nonneg (pow_nonneg hu0.le _) (by linarith)
    by_cases hcell : ∃ i, (P.cg i).cell (fibreSite P.a₀ z) = (P.cg i).cell (fibreSite P.a₀ w)
    · obtain ⟨i, hi⟩ := hcell
      have h1 := hr i _ _ hi
      have h2 := (abs_le.1 (hg.map.dist z w)).1
      linarith
    refine absurd ?_ h0
    have hL := lift_layers hg.map hη hH.layers
    have h1 : ∀ i, liftMat P.a₀ (P.Bl i) z w = 0 := fun i =>
      hL.block i z w fun h => hcell ⟨i, h⟩
    unfold LiftData.V LiftData.resid residSum
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.sum_apply,
      diagonal_apply_ne _ hzw, diagonal_apply_ne _ hzw, Finset.sum_eq_zero fun i _ => h1 i,
      add_zero, add_zero, neg_zero]
  have hρ := weightOut_rho_nonneg P.dat z w
  refine le_trans (pow_le_pow_left₀ (by linarith) ?_ k) hk
  have h1 : P.dat.rho z w ≤ 2 + Real.log P.u := by
    rw [weightOut_dat_rho hu hg.scale.mesh.1, div_le_iff₀ (by linarith), mul_comm (2 + _)]
    exact hnear
  linarith

/-- The weighted free error of §23.4 [sub:warm-lift-4]: at most `u^{a+1}` on the strip
`r ≤ 10δ^{1/8}`, and small with half of the decay off the strip, by interpolation between the
accuracy `u^{−D}` and the two exponential bounds. -/
private lemma weightOut_free {P : LiftData l l'} {c : LiftPar} {b B D a ϑ : ℝ}
    (hP : P.Ok c b B D) (hη : P.η ≤ 1 / 2) (hϑ : 0 < ϑ) (hu : 1 + Real.exp ϑ ≤ P.u)
    (hF : ∀ x y, ‖P.F x y‖ ≤ P.u ^ a * Real.exp (-(ϑ * (P.h * torusDist x y))))
    (hF' : ∀ x y, ‖P.F' x y‖ ≤ P.u ^ a * Real.exp (-(ϑ * (P.h' * torusDist x y)))) {k : ℕ}
    (hk : (k : ℝ) ≤ ϑ / 4 * P.u ^ 31) (x y : Site l) :
    (1 + P.dat.rho x y) ^ k * ‖(P.F - liftP P.a₀ * P.F' * (liftP P.a₀)ᵀ) x y‖ ≤
      (if P.h * torusDist x y ≤ 10 * P.δ ^ (1 / 8 : ℝ) then P.u ^ (a + 1) else 0) +
        P.u ^ (-((D - a - 1) / 2)) * Real.exp (-(ϑ / 4 * (P.h * torusDist x y))) := by
  have hu1 : 1 ≤ P.u := by linarith [Real.exp_pos ϑ]
  have hu0 : 0 < P.u := by linarith
  have hh := hP.grid.scale.mesh.1
  have hw := weightOut_weight_exp hu1 hh hk x y
  have hw0 : 0 ≤ (1 + P.dat.rho x y) ^ k :=
    pow_nonneg (by linarith [weightOut_rho_nonneg P.dat x y]) _
  rw [Matrix.sub_apply, weightOut_lift_entry]
  have r0 : 0 ≤ P.h * (torusDist x y : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg _)
  have hd := (abs_le.1 (hP.grid.map.dist x y)).1
  have hoff : 10 * P.δ ^ (1 / 8 : ℝ) < P.h * torusDist x y →
      ‖P.F x y - P.F' (fibreSite P.a₀ x) (fibreSite P.a₀ y)‖ ≤ P.u ^ (-D) :=
    hP.close.entries.off x y
  obtain ⟨t, ht⟩ : ∃ t, t = ‖P.F x y - P.F' (fibreSite P.a₀ x) (fibreSite P.a₀ y)‖ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = P.h * (torusDist x y : ℝ) := ⟨_, rfl⟩
  have b1 : t ≤ P.u ^ (a + 1) * Real.exp (-(ϑ * r)) := by
    have h1 : ‖P.F' (fibreSite P.a₀ x) (fibreSite P.a₀ y)‖ ≤
        P.u ^ a * (Real.exp ϑ * Real.exp (-(ϑ * r))) := by
      refine (hF' _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _))
      rw [← Real.exp_add, Real.exp_le_exp]
      have h2 := mul_le_mul_of_nonneg_left (by rw [hr]; linarith :
        r ≤ P.h' * (torusDist (fibreSite P.a₀ x) (fibreSite P.a₀ y) : ℝ) + 1) hϑ.le
      linarith
    have h3 : t ≤ P.u ^ a * Real.exp (-(ϑ * r)) +
        P.u ^ a * (Real.exp ϑ * Real.exp (-(ϑ * r))) :=
      ht ▸ (norm_sub_le _ _).trans (add_le_add (hr ▸ hF x y) h1)
    refine h3.trans ?_
    rw [Real.rpow_add hu0, Real.rpow_one]
    have h4 := mul_le_mul_of_nonneg_left hu (mul_nonneg (Real.rpow_nonneg hu0.le a)
      (Real.exp_pos (-(ϑ * r))).le)
    linarith
  have hY : 0 ≤ P.u ^ (-((D - a - 1) / 2)) * Real.exp (-(ϑ / 4 * r)) :=
    mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le
  have t0 : 0 ≤ t := ht ▸ norm_nonneg _
  rw [← ht, ← hr] at hoff
  rw [← hr] at hw r0
  rw [← ht, ← hr]
  split_ifs with hs
  · refine le_trans ?_ (le_add_of_nonneg_right hY)
    refine (mul_le_mul hw b1 t0 (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_of_le_one_right (Real.rpow_nonneg hu0.le _) (Real.exp_le_one_iff.2 ?_)
    linarith [mul_nonneg hϑ.le r0]
  · rw [zero_add]
    have b2 : t ≤ P.u ^ (-D) := hoff (not_le.1 hs)
    have b3 : t ≤ P.u ^ (-((D - a - 1) / 2)) * Real.exp (-(ϑ / 2 * r)) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le) ?_
      refine (le_of_eq (sq t)).trans ((mul_le_mul b2 b1 t0 (Real.rpow_nonneg hu0.le _)).trans_eq ?_)
      rw [mul_pow, ← Real.rpow_mul_natCast hu0.le, ← Real.exp_natCast_mul, ← mul_assoc,
        ← Real.rpow_add hu0]
      congr 2 <;> push_cast <;> ring
    refine (mul_le_mul hw b3 t0 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring

/-- The last term of `D`, §23.4 [sub:warm-lift-4]: `V' − PᵗVP` is diagonal of size
`16u^{7−B}(h')²`, and the sum over the primed sites is paid by the decay of `F'`. -/
private lemma weightOut_diagonal {P : LiftData l l'} {c : LiftPar} {b B a ϑ g : ℝ}
    (hg : P.Grid c b B) (hH : P.Host c) (hη : P.η ≤ 1 / 2) (hϑ : 0 < ϑ) (hu : 2 ≤ P.u)
    (hF' : ∀ x y, ‖P.F' x y‖ ≤ P.u ^ a * Real.exp (-(ϑ * (P.h' * torusDist x y)))) {k : ℕ}
    (hk : (k : ℝ) ≤ ϑ / 4 * P.u ^ 31) (hg0 : 0 ≤ g) (hK : WMaxLe P.dat k P.Gbar g) :
    WMaxLe P.dat k (liftP P.a₀ * P.F' * (P.V' - (liftP P.a₀)ᵀ * P.V * liftP P.a₀) * P.pen'⁻¹ *
      (liftP P.a₀)ᵀ)
      (16 * Real.exp ϑ * (16 * (1 + 4 / (ϑ / 2)) ^ 4) *
        (P.u ^ a * (P.u ^ 7 * P.u ^ (-B)) * g)) := by
  intro x y
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have hh := hg.scale.mesh.1
  obtain ⟨hh', hh'1⟩ := hg.scale'.mesh
  have hw0 : ∀ x y : Site l, 0 ≤ (1 + P.dat.rho x y) ^ k := fun x y =>
    pow_nonneg (by linarith [weightOut_rho_nonneg P.dat x y]) _
  obtain ⟨W, hW⟩ : ∃ W : Site l' → ℂ, W = fun b =>
      ((P.h' ^ 2 - P.h ^ 2 * fibreCard P.a₀ b : ℝ) : ℂ) *
        (((P.u ^ 7 : ℝ) : ℂ) * Complex.I - (liftBw P.u : ℂ) * P.ν b) := ⟨_, rfl⟩
  have hWb : ∀ b, ‖W b‖ ≤ 16 * (P.u ^ 7 * P.u ^ (-B)) * P.h' ^ 2 := fun b => by
    rw [hW]
    exact weightOut_count hg hH hu b
  have e1 : (liftP P.a₀ * P.F' * (P.V' - (liftP P.a₀)ᵀ * P.V * liftP P.a₀) * P.pen'⁻¹ *
      (liftP P.a₀)ᵀ) x y = ∑ s, P.F' (fibreSite P.a₀ x) s * W s *
        P.pen'⁻¹ s (fibreSite P.a₀ y) := by
    have e2 : liftP P.a₀ * P.F' * (P.V' - (liftP P.a₀)ᵀ * P.V * liftP P.a₀) * P.pen'⁻¹ *
        (liftP P.a₀)ᵀ = liftP P.a₀ * (P.F' * diagonal W * P.pen'⁻¹) * (liftP P.a₀)ᵀ := by
      rw [point_diag P hg.map.onto, hW]
      simp only [Matrix.mul_assoc]
    rw [e2, weightOut_lift_entry, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  have onto : ∀ s : Site l', ∃ z : Site l, fibreSite P.a₀ z = s := fun s => by
    obtain ⟨z₁, h1⟩ := hg.map.onto s.1
    obtain ⟨z₂, h2⟩ := hg.map.onto s.2
    exact ⟨(z₁, z₂), Prod.ext h1 h2⟩
  have term : ∀ s, (1 + P.dat.rho x y) ^ k *
      ‖P.F' (fibreSite P.a₀ x) s * W s * P.pen'⁻¹ s (fibreSite P.a₀ y)‖ ≤
      16 * Real.exp ϑ * (P.u ^ a * (P.u ^ 7 * P.u ^ (-B)) * g) * (P.h' ^ 2 *
        Real.exp (-(ϑ / 2 * (P.h' * torusDist (fibreSite P.a₀ x) s)))) := fun s => by
    obtain ⟨z, hz⟩ := onto s
    have h1 : (1 + P.dat.rho z y) ^ k * ‖P.pen'⁻¹ s (fibreSite P.a₀ y)‖ ≤ g := by
      have := hK z y
      unfold LiftData.Gbar at this
      rwa [weightOut_lift_entry, hz] at this
    have h2 : (1 + P.dat.rho x z) ^ k * ‖P.F' (fibreSite P.a₀ x) s‖ ≤
        P.u ^ a * (Real.exp ϑ *
          Real.exp (-(ϑ / 2 * (P.h' * torusDist (fibreSite P.a₀ x) s)))) := by
      refine (mul_le_mul (weightOut_weight_exp hu1 hh hk x z) (hF' _ _) (norm_nonneg _)
        (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hu0.le _)
      have h3 := (abs_le.1 (hg.map.dist x z)).1
      rw [hz] at h3
      have h4 : 0 ≤ P.h' * (torusDist (fibreSite P.a₀ x) s : ℝ) :=
        mul_nonneg hh'.le (Nat.cast_nonneg _)
      have h5 := mul_le_mul_of_nonneg_left (by linarith : P.h * (torusDist x z : ℝ) ≤
        P.h' * torusDist (fibreSite P.a₀ x) s + 1) (by linarith : 0 ≤ ϑ / 4)
      have h6 := mul_nonneg hϑ.le h4
      linarith
    rw [norm_mul, norm_mul]
    have h7 := mul_le_mul_of_nonneg_right (weightOut_weight_le P.dat k x z y)
      (by positivity : 0 ≤ ‖P.F' (fibreSite P.a₀ x) s‖ * ‖W s‖ *
        ‖P.pen'⁻¹ s (fibreSite P.a₀ y)‖)
    refine h7.trans ?_
    have h8 := mul_le_mul (mul_le_mul h2 (hWb s) (norm_nonneg _) (mul_nonneg
      (Real.rpow_nonneg hu0.le _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))) h1
      (mul_nonneg (hw0 z y) (norm_nonneg _)) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) ((norm_nonneg _).trans (hWb s)))
    refine (le_of_eq ?_).trans (h8.trans_eq ?_) <;> ring
  rw [e1]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw0 x y)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun s _ => term s).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h9 : 0 ≤ P.u ^ a * (P.u ^ 7 * P.u ^ (-B)) * g := mul_nonneg (mul_nonneg
    (Real.rpow_nonneg hu0.le _) (mul_nonneg (pow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _))) hg0
  refine (mul_le_mul_of_nonneg_left (weightOut_exp_sum hh' hh'1 (half_pos hϑ) (fibreSite P.a₀ x))
    (mul_nonneg (by positivity) h9)).trans_eq ?_
  ring

end Data

/-! ### The powers of `u` -/

/-- A constant below `u` costs one power of `u`. -/
private lemma weightOut_pow {u K s t : ℝ} (hu : 1 ≤ u) (hK : K ≤ u) (h : s + 1 ≤ t) :
    K * u ^ s ≤ u ^ t := by
  have hu0 : 0 < u := by linarith
  refine (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hu0.le s)).trans ?_
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_exponent_le hu h)
  rw [Real.rpow_add hu0, Real.rpow_one, mul_comm]

/-- The strip `r ≤ 10δ^{1/8}` lies in a square of scaled side `24u^{−b/8}`, §23.4
[sub:warm-lift-4]. -/
private lemma weightOut_strip {l l' : ℕ} [NeZero l] [NeZero l'] {P : LiftData l l'} {c : LiftPar}
    {b B : ℝ} (hg : P.Grid c b B) (hu : 24 ≤ P.u) (hb : 8 ≤ b) (hB : b / 8 ≤ B) :
    0 ≤ 10 * P.δ ^ (1 / 8 : ℝ) ∧
      2 * (10 * P.δ ^ (1 / 8 : ℝ)) + P.h ≤ 24 * P.u ^ (-(b / 8)) ∧
        24 * P.u ^ (-(b / 8)) ≤ 1 := by
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have pow0 : ∀ s : ℝ, 0 ≤ P.u ^ s := fun s => Real.rpow_nonneg hu0.le s
  have δ0 : 0 ≤ P.δ := le_trans (div_nonneg (pow0 _) two_pos.le) hg.square.1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = P.u ^ (-(b / 8)) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := hσ ▸ pow0 _
  rw [← hσ]
  refine ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg δ0 _), ?_, ?_⟩
  · have h1 : P.δ ^ (1 / 8 : ℝ) ≤ 1.1 * σ := by
      have h2 : P.δ ≤ (1.1 * σ) ^ 8 := by
        refine hg.square.2.trans ?_
        have e : σ ^ 8 = P.u ^ (-b) := by
          rw [hσ, ← Real.rpow_mul_natCast hu0.le]
          refine congrArg (fun s : ℝ => P.u ^ s) ?_
          push_cast
          ring
        rw [mul_pow, e]
        exact mul_le_mul_of_nonneg_right (by norm_num) (pow0 _)
      refine (Real.rpow_le_rpow δ0 h2 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : P.h ≤ 2 * σ := by
      refine (hg.map.mesh.2.1.trans hg.mesh).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
      rw [hσ]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    linarith
  · have h1 : σ ≤ P.u ^ (-1 : ℝ) := hσ ▸ Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : P.u⁻¹ ≤ 24⁻¹ := inv_anti₀ (by norm_num) hu
    linarith

/-! ### (23.19) and the trial inverse -/

/-- (23.19) [eq:G58]: at every order `j` chosen after `b, B` the weighted maximum of `D` is at most
`u^{C₂}`, off the strip `r ≤ 10δ^{1/8}` it is at most `u^{−D₉}`, and the weighted columns of `VD`
sum to at most `u^{−D₉}`; `C₂` does not depend on `j` or `D₉`. -/
theorem weight_error (c : LiftPar) (hc : c.Ok) : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ D₉ : ℝ, 0 < D₉ →
    LiftFor c fun j l _ _ _ P => P.MomIn' c (j + 13) →
      WMaxLe P.dat (j + 4) P.Dm (P.u ^ C₂) ∧
      (∀ x y : Site l, 10 * P.δ ^ (1 / 8 : ℝ) < P.h * torusDist x y →
        (1 + P.dat.rho x y) ^ (j + 4) * ‖P.Dm x y‖ ≤ P.u ^ (-D₉)) ∧
      WColLe P.dat j (P.V * P.Dm) (P.u ^ (-D₉)) := by
  obtain ⟨a, ϑ, ha, hϑ, HF⟩ := decay_high
  obtain ⟨m, hm, HR⟩ := lift_rowMass c hc
  obtain ⟨g, hg, HK⟩ := weight_lift c hc
  refine ⟨a + 2, by linarith, fun D₉ hD₉ => ?_⟩
  obtain ⟨D₁, b₁, HR⟩ := HR
  obtain ⟨D₂, b₂, HK⟩ := HK
  -- the accuracies, in the order of §23.4
  obtain ⟨D', hD'⟩ : ∃ D', D' = D₉ + m + 65 := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = m + g + D' + 4 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = max (max D₁ D₂) (2 * e₁ + a + 1) := ⟨_, rfl⟩
  refine ⟨D, max (max b₁ b₂) (8 * (a + g + m + D' + 5)), fun b hb => ?_⟩
  have hb1 : b₁ ≤ b := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hb2 : b₂ ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hb3 : 8 * (a + g + m + D' + 5) ≤ b := (le_max_right _ _).trans hb
  obtain ⟨B₁, HR⟩ := HR b hb1
  obtain ⟨B₂, HK⟩ := HK b hb2
  refine ⟨max (max B₁ B₂) (max (a + g + D' + 9) (b / 8)), fun B hB j => ?_⟩
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  have hB2 : B₂ ≤ B := (le_max_right _ _).trans ((le_max_left _ _).trans hB)
  have hB3 : a + g + D' + 9 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hB4 : b / 8 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  obtain ⟨u₁, HR⟩ := HR B hB1 0
  obtain ⟨u₂, HK⟩ := HK B hB2 (j + 8)
  obtain ⟨u₃, hlog⟩ := weightOut_log (j + 4)
  obtain ⟨C₁, hC₁⟩ : ∃ C, C = 4 * Real.exp (ϑ / 4) * (16 * (1 + 4 / (ϑ / 4)) ^ 4) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C, C = 16 * Real.exp ϑ * (16 * (1 + 4 / (ϑ / 2)) ^ 4) := ⟨_, rfl⟩
  have C1 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have C3 : 0 ≤ C₃ := by rw [hC₃]; positivity
  have j0 : 0 ≤ ((j + 4 : ℕ) : ℝ) / (ϑ / 4) := by positivity
  refine ⟨max (max u₁ u₂) (max u₃ (1025 + Real.exp ϑ + C₁ + C₃ +
    ((j + 4 : ℕ) : ℝ) / (ϑ / 4))), fun l l' _ _ P hu hP hmom => ?_⟩
  have hu' := (le_max_right _ _).trans hu
  have huK := (le_max_right _ _).trans hu'
  have he := Real.exp_pos ϑ
  have hu1025 : 1025 ≤ P.u := by linarith
  have huE : 1 + Real.exp ϑ ≤ P.u := by linarith
  have huC1 : C₁ ≤ P.u := by linarith
  have huC3 : C₃ ≤ P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have huj : ((j + 4 : ℕ) : ℝ) ≤ ϑ / 4 * P.u ^ 31 := by
    have h1 : ((j + 4 : ℕ) : ℝ) / (ϑ / 4) ≤ P.u := by linarith
    rw [div_le_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hu1 (by norm_num : 31 ≠ 0))
      (by linarith : 0 ≤ ϑ / 4)
    linarith
  have hlogk := hlog P.u ((le_max_left _ _).trans hu')
  have hlogj : (3 + Real.log P.u) ^ j ≤ P.u :=
    (pow_le_pow_right₀ (by linarith [Real.log_nonneg hu1]) (by omega)).trans hlogk
  have hP1 := weightOut_ok_mono (hD ▸ (le_max_left _ _).trans (le_max_left _ _) : D₁ ≤ D) hu1 hP
  have hP2 := weightOut_ok_mono (hD ▸ (le_max_right _ _).trans (le_max_left _ _) : D₂ ≤ D) hu1 hP
  have hP3 := weightOut_ok_mono (hD ▸ le_max_right _ _ : 2 * e₁ + a + 1 ≤ D) hu1 hP
  have hG := hP.grid
  have hη := weightOut_tol hG (by linarith) (by linarith : (1 : ℝ) ≤ B)
  obtain ⟨hh, hh1⟩ := hG.scale.mesh
  have hh' := hG.scale'.mesh.1
  have hl1 : 1 ≤ P.h * l := by linarith [hG.scale.side]
  have pow0 : ∀ s : ℝ, 0 ≤ P.u ^ s := fun s => Real.rpow_nonneg hu0.le s
  have hmon : ∀ {s t : ℝ}, s ≤ t → P.u ^ s ≤ P.u ^ t := fun h =>
    Real.rpow_le_rpow_of_exponent_le hu1 h
  -- the kernels
  have hF := HF l P.u P.h P.aS P.X (by linarith) hG.scale hP.close.form hG.scalar.1 hG.scalar.2.1
  have hF' := HF l' P.u P.h' (P.d' / P.h' ^ 2) P.X' (by linarith) hG.scale' hP.close.form'
    (div_nonneg hG.energy.2.2.1 (sq_nonneg _))
    (div_le_one_of_le₀ hG.energy.2.2.2 (sq_nonneg _))
  have hK : WMaxLe P.dat (j + 4) P.Gbar (P.u ^ g) := by
    have h1 := HK l l' P ((le_max_right _ _).trans ((le_max_left _ _).trans hu)) hP2 hmom
    rw [(point_host hc hu1 hG hP.host).2.2.2.1] at h1
    exact weightOut_mono (by omega) h1
  -- the masses of the rows of `V`
  have mass0 : ∀ z : Site l, 0 ≤ ∑ w, ‖P.V z w‖ := fun z =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmass := (HR l l' P ((le_max_left _ _).trans ((le_max_left _ _).trans hu)) hP1).1
  have hbox : ∀ (v : Site l) (n : ℕ), 1 ≤ n → n ≤ l → P.h * n ≤ 1 →
      ∑ z ∈ Packet.latBox v n n, ∑ w, ‖P.V z w‖ ≤ P.u ^ m := fun v n h1 h2 h3 =>
    (hmass v n h1 h2 h3).trans (mul_le_of_le_one_right (pow0 _) h3)
  have hsV := weightOut_V_symm hG hη hP.host
  -- the bound of the free error
  obtain ⟨χ, hχ⟩ : ∃ χ : Site l → Site l → ℝ, χ = fun x y =>
      (if P.h * torusDist x y ≤ 10 * P.δ ^ (1 / 8 : ℝ) then P.u ^ (a + 1) else 0) +
        P.u ^ (-e₁) * Real.exp (-(ϑ / 4 * (P.h * torusDist x y))) := ⟨_, rfl⟩
  have χ0 : ∀ x y, 0 ≤ χ x y := fun x y => by
    rw [hχ]
    refine add_nonneg ?_ (mul_nonneg (pow0 _) (Real.exp_pos _).le)
    split_ifs
    · exact pow0 _
    · exact le_rfl
  have χc : ∀ x y, χ x y = χ y x := fun x y => by
    rw [hχ]
    dsimp only
    rw [weightOut_dist_comm x y]
  have exp1 : ∀ x y : Site l,
      P.u ^ (-e₁) * Real.exp (-(ϑ / 4 * (P.h * torusDist x y))) ≤ P.u ^ (-e₁) := fun x y =>
    mul_le_of_le_one_right (pow0 _) (Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg (by linarith) (mul_nonneg hh.le (Nat.cast_nonneg _)))))
  have hΔ : ∀ x y, (1 + P.dat.rho x y) ^ (j + 4) *
      ‖(P.F - liftP P.a₀ * P.F' * (liftP P.a₀)ᵀ) x y‖ ≤ χ x y := fun x y => by
    have h1 := weightOut_free hP3 hη hϑ huE hF hF' huj x y
    rw [show (2 * e₁ + a + 1 - a - 1) / 2 = e₁ by ring] at h1
    rw [hχ]
    exact h1
  -- the sums against the masses
  obtain ⟨S, hSd⟩ : ∃ S, S = P.u ^ (-(D' + g + 2)) := ⟨_, rfl⟩
  have hS : ∀ y, ∑ z, (∑ w, ‖P.V z w‖) * χ z y ≤ S := fun y => by
    obtain ⟨s0, s1, s2⟩ := weightOut_strip hG (by linarith) (by linarith) hB4
    have h1 := weightOut_mass_strip mass0 hh hl1 s0 s1 s2 (pow0 _) hmass y
    have h2 := weightOut_avg_exp mass0 hh hh1 hl1 (by linarith : 0 < ϑ / 4) hbox y
    have h3 : ∑ z, (∑ w, ‖P.V z w‖) * χ z y =
        (P.u ^ (a + 1) * ∑ z, (if P.h * torusDist z y ≤ 10 * P.δ ^ (1 / 8 : ℝ) then
          ∑ w, ‖P.V z w‖ else 0)) +
        (P.u ^ (-e₁) * ∑ z, ((∑ w, ‖P.V z w‖) *
          Real.exp (-(ϑ / 4 * (P.h * torusDist y z))))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hχ, weightOut_dist_comm y z]
      dsimp only
      split_ifs <;> ring
    rw [h3]
    have h4 : P.u ^ (a + 1) * (P.u ^ m * (24 * P.u ^ (-(b / 8)))) ≤
        P.u ^ (-(D' + g + 3)) := by
      have e : P.u ^ (a + 1) * (P.u ^ m * (24 * P.u ^ (-(b / 8)))) =
          24 * P.u ^ (a + 1 + m + -(b / 8)) := by
        rw [Real.rpow_add hu0 _ (-(b / 8)), Real.rpow_add hu0 _ m]
        ring
      rw [e]
      exact weightOut_pow hu1 (by linarith) (by linarith)
    have h5 : P.u ^ (-e₁) * (4 * Real.exp (ϑ / 4) * P.u ^ m *
        (16 * (1 + 4 / (ϑ / 4)) ^ 4)) ≤ P.u ^ (-(D' + g + 3)) := by
      have e : P.u ^ (-e₁) * (4 * Real.exp (ϑ / 4) * P.u ^ m *
          (16 * (1 + 4 / (ϑ / 4)) ^ 4)) = C₁ * P.u ^ (-e₁ + m) := by
        rw [Real.rpow_add hu0, hC₁]
        ring
      rw [e]
      exact weightOut_pow hu1 huC1 (by linarith)
    have h6 := weightOut_pow (t := -(D' + g + 2)) hu1 (by linarith : (2 : ℝ) ≤ P.u)
      (by linarith : -(D' + g + 3) + 1 ≤ -(D' + g + 2))
    have h7 := mul_le_mul_of_nonneg_left h1 (pow0 (a + 1))
    have h8 := mul_le_mul_of_nonneg_left h2 (pow0 (-e₁))
    rw [hSd]
    linarith
  have hS2 : ∀ x, ∑ z, (∑ w, ‖P.V z w‖) * χ x z ≤ S := fun x => by
    simp only [χc x]
    exact hS x
  -- the entries of `D`
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = P.u ^ (-D') := ⟨_, rfl⟩
  have ξ0 : 0 ≤ ξ := hξ ▸ pow0 _
  have hE := weightOut_diagonal hG hP.host hη hϑ (by linarith) hF' huj (pow0 g) hK
  have hDm : ∀ x y, (1 + P.dat.rho x y) ^ (j + 4) * ‖P.Dm x y‖ ≤ χ x y + ξ := fun x y => by
    have h1 := weightOut_core hu0.le (pow0 g) hΔ
      (weightOut_cross hG hP.host hη hu1 hmom.2 hlogk) hK hS2 hE x y
    refine h1.trans (add_le_add le_rfl ?_)
    have h2 : S * (P.u * P.u ^ g) = P.u ^ (-(D' + 1)) := by
      have e : -(D' + 1) = -(D' + g + 2) + (1 + g) := by ring
      rw [e, Real.rpow_add hu0, Real.rpow_add hu0 1, Real.rpow_one, hSd]
    have h3 : C₃ * (P.u ^ a * (P.u ^ 7 * P.u ^ (-B)) * P.u ^ g) ≤ P.u ^ (-(D' + 1)) := by
      have e : P.u ^ a * (P.u ^ 7 * P.u ^ (-B)) * P.u ^ g = P.u ^ (a + (7 + -B) + g) := by
        rw [Real.rpow_add hu0 _ g, Real.rpow_add hu0 a, Real.rpow_add hu0 7,
          show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [e]
      exact weightOut_pow hu1 huC3 (by linarith)
    rw [hC₃] at h3
    have h4 := weightOut_pow (t := -D') hu1 (by linarith : (2 : ℝ) ≤ P.u)
      (by linarith : -(D' + 1) + 1 ≤ -D')
    rw [hξ, h2]
    linarith
  refine ⟨fun x y => ?_, fun x y hxy => ?_, ?_⟩
  · have h1 : χ x y ≤ P.u ^ (a + 1) + P.u ^ (-e₁) := by
      rw [hχ]
      refine add_le_add ?_ (exp1 x y)
      split_ifs
      · exact le_rfl
      · exact pow0 _
    have h2 : P.u ^ (-e₁) ≤ P.u ^ (a + 1) := hmon (by linarith)
    have h3 : ξ ≤ P.u ^ (a + 1) := hξ ▸ hmon (by linarith)
    have h4 := weightOut_pow (t := a + 2) hu1 (by linarith : (3 : ℝ) ≤ P.u)
      (by linarith : a + 1 + 1 ≤ a + 2)
    linarith [hDm x y]
  · have h1 : χ x y ≤ P.u ^ (-e₁) := by
      rw [hχ]
      dsimp only
      rw [ite_eq_right (not_le.2 hxy), zero_add]
      exact exp1 x y
    have h2 : P.u ^ (-e₁) ≤ P.u ^ (-D') := hmon (by linarith)
    have h4 := weightOut_pow (t := -D₉) hu1 (by linarith : (2 : ℝ) ≤ P.u)
      (by linarith : -D' + 1 ≤ -D₉)
    linarith [hDm x y]
  · have hS' : ∀ y : Site l, ∑ z, (∑ w, ‖P.V z w‖) * ((1 + P.dat.rho z y) ^ 4)⁻¹ ≤
        1024 * P.u ^ m * (P.u ^ 31) ^ 2 := fun y => by
      have h1 := weightOut_avg_poly mass0 hh hh1 hl1 (one_le_pow₀ hu1 : 1 ≤ P.u ^ 31) hbox y |>.2
      simp only [weightOut_dat_rho hu1 hh]
      exact h1
    have h1 := (weightOut_column hu0.le ξ0 χ0
      (weightOut_cross hG hP.host hη hu1 hmom.2 hlogj) hsV hDm hS hS').2
    refine fun y => (h1 y).trans ?_
    have h2 : P.u * S ≤ P.u ^ (-(D₉ + 1)) := by
      have e : P.u * S = 1 * P.u ^ (1 + -(D' + g + 2)) := by
        rw [Real.rpow_add hu0, Real.rpow_one, hSd, one_mul]
      rw [e]
      exact weightOut_pow hu1 hu1 (by linarith)
    have h3 : P.u * (ξ * (1024 * P.u ^ m * (P.u ^ 31) ^ 2)) ≤ P.u ^ (-(D₉ + 1)) := by
      have e : P.u * (ξ * (1024 * P.u ^ m * (P.u ^ 31) ^ 2)) =
          1024 * P.u ^ (1 + (-D' + (m + 62))) := by
        rw [Real.rpow_add hu0, Real.rpow_one, Real.rpow_add hu0, Real.rpow_add hu0, hξ,
          show (62 : ℝ) = ((62 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      rw [e]
      exact weightOut_pow hu1 (by linarith) (by linarith)
    have h4 := weightOut_pow (t := -D₉) hu1 (by linarith : (2 : ℝ) ≤ P.u)
      (by linarith : -(D₉ + 1) + 1 ≤ -D₉)
    rw [mul_add]
    linarith

/-- A consequence at each point, for `u` large after the order, keeps the order of choices of §23.4
[sub:warm-lift-4]. -/
private lemma weightOut_imp {c : LiftPar}
    {S T : ℕ → ∀ (l l' : ℕ) [NeZero l] [NeZero l'], LiftData l l' → Prop} (h : LiftFor c S)
    (hST : ∀ j, ∃ u₁ : ℝ, ∀ (l l' : ℕ) [NeZero l] [NeZero l'] (P : LiftData l l') (b B D : ℝ),
      u₁ ≤ P.u → P.Ok c b B D → S j l l' P → T j l l' P) : LiftFor c T := by
  obtain ⟨D, b₀, h⟩ := h
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, h⟩ := h b hb
  refine ⟨B₀, fun B hB j => ?_⟩
  obtain ⟨u₀, h⟩ := h B hB j
  obtain ⟨u₁, hST⟩ := hST j
  exact ⟨max u₀ u₁, fun l l' _ _ P hu hP => hST l l' P b B D ((le_max_right _ _).trans hu) hP
    (h l l' P ((le_max_left _ _).trans hu) hP)⟩

/-- A statement at every order holds at the shifted orders. -/
private lemma weightOut_shift {c : LiftPar}
    {S : ℕ → ∀ (l l' : ℕ) [NeZero l] [NeZero l'], LiftData l l' → Prop} (h : LiftFor c S)
    (n : ℕ) : LiftFor c fun j => S (j + n) := by
  obtain ⟨D, b₀, h⟩ := h
  refine ⟨D, b₀, fun b hb => ?_⟩
  obtain ⟨B₀, h⟩ := h b hb
  exact ⟨B₀, fun B hB j => h B hB (j + n)⟩

/-- `G⁰ − Ḡ = (I − G⁰V)D`, which is (23.12) [eq:G51] with the matrix `D` of §23.4
[sub:warm-lift-4]. -/
private lemma weightOut_identity {l l' : ℕ} [NeZero l] [NeZero l'] (P : LiftData l l')
    (hu : 0 < P.u) (hh : 0 < P.h) (hh' : 0 < P.h') (d1 : IsUnit (P.pen P.ν₀).det)
    (d2 : IsUnit P.pen'.det) : P.G₀ - P.Gbar = (1 - P.G₀ * P.V) * P.Dm := by
  obtain ⟨p1, p2⟩ := point_pencil P hu hh hh'
  have det : ∀ {m : ℕ} [NeZero m] {k a : ℝ} (hk : 0 < k) (Z : Site m → ℝ),
      IsUnit (fieldPencil (respHam Z) 4 1 (stdHt k (P.u ^ 7) a)).det := fun {m} _ {k a} hk Z =>
    isUnit_iff_ne_zero.2 (root_det_ne_zero (hopping_isHermitian.add
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x))))
      one_pos fun x => by
        have e : (stdHt k (P.u ^ 7) a x).im = k ^ 2 * P.u ^ 7 := by
          simp only [stdHt, Complex.im_ofReal_mul, Complex.sub_im, Complex.mul_I_im,
            Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        rw [e]
        positivity)
  rw [p1] at d1
  rw [p2] at d2
  have id := trial_identity (liftP P.a₀) (det hh P.X) d1 (det hh' P.X') d2
  rw [← p1, ← p2] at id
  have eF : (fieldPencil (respHam P.X) 4 1 (stdHt P.h (P.u ^ 7) P.aS))⁻¹ = P.F := rfl
  have eF' : (fieldPencil (respHam P.X') 4 1 (stdHt P.h' (P.u ^ 7) (P.d' / P.h' ^ 2)))⁻¹ =
      P.F' := rfl
  have eG : (P.pen P.ν₀)⁻¹ = P.G₀ := rfl
  rw [eF, eF', eG] at id
  unfold LiftData.Dm LiftData.Gbar
  rw [id]
  simp only [Matrix.mul_add, Matrix.mul_assoc]

/-- After (23.19) [eq:G58]: `(G⁰ − Ḡ)(I + VD) = D − ḠVD`, and the weighted maximum of `G⁰ − Ḡ − D`
is at most `u^{−D₁₁}` by the inverse series. -/
theorem weight_trial (c : LiftPar) (hc : c.Ok) (D₁₁ : ℝ) (hD : 0 < D₁₁) :
    LiftFor c fun j _ _ _ _ P => P.MomIn' c (j + 13) →
      (P.G₀ - P.Gbar) * (1 + P.V * P.Dm) = P.Dm - P.Gbar * P.V * P.Dm ∧
        WMaxLe P.dat j (P.G₀ - P.Gbar - P.Dm) (P.u ^ (-D₁₁)) := by
  obtain ⟨C₂, hC₂, HE⟩ := weight_error c hc
  obtain ⟨g, hg, HK⟩ := weight_lift c hc
  obtain ⟨_, -, HT⟩ := trial_decay c hc
  obtain ⟨M, hM⟩ : ∃ M, M = max C₂ g := ⟨_, rfl⟩
  have hM1 : C₂ ≤ M := hM ▸ le_max_left _ _
  have hM2 : g ≤ M := hM ▸ le_max_right _ _
  refine weightOut_imp (liftFor_and (HE (D₁₁ + M + 2) (by linarith))
    (liftFor_and (weightOut_shift HK 8) HT)) fun j => ⟨4, fun l l' _ _ P b B D hu hP hS hmom => ?_⟩
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  obtain ⟨hE, hK, -, hT⟩ := hS
  obtain ⟨hDmax, -, hcol⟩ := hE hmom
  have hK := hK hmom
  rw [(point_host hc hu1 hP.grid hP.host).2.2.2.1] at hK
  have hKj : WMaxLe P.dat j P.Gbar (P.u ^ g) := weightOut_mono (by omega) hK
  have hDj := weightOut_mono (by omega : j ≤ j + 4) hDmax
  have d1 := (hT P.ν₀ fun x => by
    rw [sub_self, norm_zero]
    linarith [hc.center.1]).1
  have id := weightOut_identity P hu0 hP.grid.scale.mesh.1 hP.grid.scale'.mesh.1 d1 hP.host.root.1
  have e1 : P.G₀ - P.Gbar = P.Dm - P.G₀ * (P.V * P.Dm) := by
    rw [id, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · have e2 : P.G₀ = P.Gbar + (P.G₀ - P.Gbar) := (add_sub_cancel _ _).symm
    calc (P.G₀ - P.Gbar) * (1 + P.V * P.Dm)
        = (P.G₀ - P.Gbar) + (P.G₀ - P.Gbar) * (P.V * P.Dm) := by
          rw [Matrix.mul_add, Matrix.mul_one]
      _ = P.Dm - P.G₀ * (P.V * P.Dm) + (P.G₀ * (P.V * P.Dm) - P.Gbar * (P.V * P.Dm)) := by
          rw [Matrix.sub_mul, ← e1]
      _ = P.Dm - P.Gbar * P.V * P.Dm := by
          rw [Matrix.mul_assoc]
          abel
  · have pow0 : ∀ s : ℝ, 0 ≤ P.u ^ s := fun s => Real.rpow_nonneg hu0.le s
    obtain ⟨N, hN⟩ : ∃ N, N = P.V * P.Dm := ⟨_, rfl⟩
    rw [← hN] at e1 hcol
    have hNn : WColLe P.dat j (-N) (P.u ^ (-(D₁₁ + M + 2))) := fun y => by
      simp only [Matrix.neg_apply, norm_neg]
      exact hcol y
    have ser : P.G₀ - P.Gbar - P.Dm =
        (P.G₀ - P.Gbar - P.Dm) * (-N) + (P.Dm + P.Gbar) * (-N) := by
      rw [← Matrix.add_mul]
      have e3 : P.G₀ - P.Gbar - P.Dm + (P.Dm + P.Gbar) = P.G₀ := by abel
      rw [e3, Matrix.mul_neg]
      nth_rewrite 1 [e1]
      abel
    have half : P.u ^ (-(D₁₁ + M + 2)) ≤ 1 / 2 := by
      have h1 := weightOut_pow (t := 0) hu1 (by linarith : (2 : ℝ) ≤ P.u)
        (by linarith : -(D₁₁ + M + 2) + 1 ≤ 0)
      rw [Real.rpow_zero] at h1
      linarith
    have hKN := weight_mul P.dat j (add_nonneg (pow0 _) (pow0 _)) (weightOut_add hDj hKj) hNn
    have fin := weightOut_absorb half ser hNn hKN
    refine fun x y => (fin x y).trans ?_
    have hm : ∀ {s : ℝ}, s ≤ M → P.u ^ s ≤ P.u ^ M := fun h =>
      Real.rpow_le_rpow_of_exponent_le hu1 h
    have h2 := mul_le_mul_of_nonneg_right (add_le_add (hm hM1) (hm hM2))
      (pow0 (-(D₁₁ + M + 2)))
    have h3 : P.u ^ M * P.u ^ (-(D₁₁ + M + 2)) = P.u ^ (-(D₁₁ + 2)) := by
      rw [← Real.rpow_add hu0]
      congr 1
      ring
    have h4 := weightOut_pow (t := -D₁₁) hu1 hu (by linarith : -(D₁₁ + 2) + 1 ≤ -D₁₁)
    linarith

/-- The final field adjustment after (23.19) [eq:G58]: the weighted maximum of `G − G⁰` is at most
`u^{−D₁₁}`. -/
theorem weight_exact (c : LiftPar) (hc : c.Ok) (D₁₁ : ℝ) (hD : 0 < D₁₁) :
    LiftFor c fun j _ _ _ _ P => P.MomIn' c (j + 17) →
      WMaxLe P.dat j (P.dat.G - P.G₀) (P.u ^ (-D₁₁)) := by
  obtain ⟨C₂, hC₂, HE⟩ := weight_error c hc
  obtain ⟨g, hg, HK⟩ := weight_lift c hc
  obtain ⟨_, -, HT⟩ := trial_decay c hc
  obtain ⟨_, -, HX⟩ := lift_exact c hc
  obtain ⟨M, hM⟩ : ∃ M, M = max C₂ g + 1 := ⟨_, rfl⟩
  have hM1 : C₂ + 1 ≤ M := by linarith [le_max_left C₂ g]
  have hM2 : g + 1 ≤ M := by linarith [le_max_right C₂ g]
  obtain ⟨D₆, hD₆⟩ : ∃ D₆, D₆ = D₁₁ + 2 * M + 3 := ⟨_, rfl⟩
  refine weightOut_imp (liftFor_and (weightOut_shift (HE 1 one_pos) 4)
    (liftFor_and (weightOut_shift HK 12) (liftFor_and (weightOut_shift
      (weight_trial c hc 1 one_pos) 4) (liftFor_and HT (HX D₆ (by linarith))))))
    fun j => ⟨32 + 8 / c.ym, fun l l' _ _ P b B D hu hP hS hmom => ?_⟩
  have y0 := hc.center.1
  have hy8 : 0 < 8 / c.ym := by positivity
  have hu32 : 32 ≤ P.u := by linarith
  have huy : 8 / c.ym ≤ P.u := by linarith
  have hu1 : 1 ≤ P.u := by linarith
  have hu0 : 0 < P.u := by linarith
  have hh := hP.grid.scale.mesh.1
  have hh1 := hP.grid.scale.mesh.2
  obtain ⟨hE, hK, hW, ⟨-, hT⟩, hX⟩ := hS
  have hDmax := weightOut_mono (by omega : j + 4 ≤ j + 4 + 4) (hE hmom).1
  have hK := hK hmom
  rw [(point_host hc hu1 hP.grid hP.host).2.2.2.1] at hK
  have hKj : WMaxLe P.dat (j + 4) P.Gbar (P.u ^ g) := weightOut_mono (by omega) hK
  have hWj := (hW hmom).2
  have pow0 : ∀ s : ℝ, 0 ≤ P.u ^ s := fun s => Real.rpow_nonneg hu0.le s
  have hmon : ∀ {s t : ℝ}, s ≤ t → P.u ^ s ≤ P.u ^ t := fun h =>
    Real.rpow_le_rpow_of_exponent_le hu1 h
  -- the trial inverse through order `j + 4`
  have hG₀ : WMaxLe P.dat (j + 4) P.G₀ (P.u ^ M) := fun x y => by
    have h1 := weightOut_add (weightOut_add hWj hDmax) hKj x y
    have e : P.G₀ - P.Gbar - P.Dm + P.Dm + P.Gbar = P.G₀ := by abel
    rw [e] at h1
    refine h1.trans ?_
    have h2 : P.u ^ (-1 : ℝ) ≤ P.u ^ (M - 1) := hmon (by linarith)
    have h3 : P.u ^ C₂ ≤ P.u ^ (M - 1) := hmon (by linarith)
    have h4 : P.u ^ g ≤ P.u ^ (M - 1) := hmon (by linarith)
    have h5 := weightOut_pow (t := M) hu1 (by linarith : (3 : ℝ) ≤ P.u)
      (by linarith : M - 1 + 1 ≤ M)
    linarith
  -- the two pencils
  have near : ∀ x, ‖P.dat.ν x - P.ν₀ x‖ ≤ c.ym / 8 := fun x => by
    refine (hX.field x).trans ?_
    have h1 := inv_anti₀ hy8 huy
    rw [inv_div, ← Real.rpow_neg_one] at h1
    exact (hmon (by linarith : -D₆ ≤ -1)).trans h1
  have d1 := (hT P.dat.ν near).1
  have d0 := (hT P.ν₀ fun x => by
    rw [sub_self, norm_zero]
    linarith).1
  have hrem : Anderson2D.Grid.remVar (1 / P.u) (liftTime P.u P.h) = warmBeta P.u P.h :=
    (point_scale (l := l) hu1 hh).2.1.symm
  have eG : P.dat.G = (P.pen P.dat.ν)⁻¹ := by
    unfold LiftData.dat stateData' stateG' LiftData.pen
    simp only [hrem]
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Site l) (Site l) ℂ,
      Z = diagonal fun x => (warmBeta P.u P.h : ℂ) * (P.dat.ν x - P.ν₀ x) := ⟨_, rfl⟩
  have eZ : P.pen P.ν₀ = P.pen P.dat.ν + Z := by
    unfold LiftData.pen
    rw [root_pencil_eq, root_pencil_eq, hZ, sub_add, diagonal_sub]
    refine congrArg (fun T => respHam' P.base P.X - diagonal T) (funext fun x => ?_)
    ring
  have ident : P.dat.G - P.G₀ = P.dat.G * (Z * P.G₀) := by
    have h1 : P.dat.G * (P.pen P.ν₀ * P.G₀) = P.dat.G := by
      unfold LiftData.G₀
      rw [mul_nonsing_inv _ d0, Matrix.mul_one]
    have h2 : P.dat.G * P.pen P.dat.ν = 1 := by rw [eG, nonsing_inv_mul _ d1]
    rw [eZ, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, h2, Matrix.one_mul] at h1
    rw [sub_eq_iff_eq_add, add_comm]
    exact h1.symm
  -- the weighted columns of `ZG⁰`
  have hcol : WColLe P.dat j (Z * P.G₀) (P.u ^ (-(D₁₁ + M + 1))) := fun y => by
    obtain ⟨n0, hs⟩ := weightOut_torus (ℓ := P.u ^ 31 / P.h)
      (by rw [le_div_iff₀ hh, one_mul]; exact hh1.trans (one_le_pow₀ hu1)) y
    have hβ : warmBeta P.u P.h = P.h ^ 2 / P.u ^ 61 := by
      unfold warmBeta
      rw [Real.exp_neg, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
        Real.exp_log hu0]
      field_simp
    have β0 : 0 ≤ warmBeta P.u P.h := by
      rw [hβ]
      positivity
    have term : ∀ x, (1 + P.dat.rho x y) ^ j * ‖(Z * P.G₀) x y‖ ≤
        warmBeta P.u P.h * P.u ^ (-D₆) * P.u ^ M *
          ((1 + (torusDist y x : ℝ) / (P.u ^ 31 / P.h)) ^ 4)⁻¹ := fun x => by
      have hρ := weightOut_rho_nonneg P.dat x y
      have e : (torusDist y x : ℝ) / (P.u ^ 31 / P.h) = P.dat.rho x y := by
        rw [weightOut_dat_rho hu1 hh, weightOut_dist_comm y x, div_div_eq_mul_div, mul_comm]
      have hw : 0 < (1 + P.dat.rho x y) ^ 4 := by positivity
      have h1 := hG₀ x y
      rw [pow_add] at h1
      rw [e, hZ, Matrix.diagonal_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg β0, ← div_eq_mul_inv, le_div_iff₀ hw]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hX.field x) β0) h1 (by positivity)
        (mul_nonneg β0 (pow0 _))
      linarith
    refine (Finset.sum_le_sum fun x _ => term x).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hs
      (mul_nonneg (mul_nonneg β0 (pow0 _)) (pow0 _))).trans ?_
    have e : warmBeta P.u P.h * P.u ^ (-D₆) * P.u ^ M * (16 * (P.u ^ 31 / P.h) ^ 2) =
        16 * P.u ^ (1 + (-D₆ + M)) := by
      rw [Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_one, hβ]
      field_simp
    rw [e]
    exact weightOut_pow hu1 (by linarith) (by linarith)
  have half : P.u ^ (-(D₁₁ + M + 1)) ≤ 1 / 2 := by
    have h1 := weightOut_pow (t := 0) hu1 (by linarith : (2 : ℝ) ≤ P.u)
      (by linarith : -(D₁₁ + M + 1) + 1 ≤ 0)
    rw [Real.rpow_zero] at h1
    linarith
  have ser : P.dat.G - P.G₀ = (P.dat.G - P.G₀) * (Z * P.G₀) + P.G₀ * (Z * P.G₀) := by
    rw [← Matrix.add_mul, sub_add_cancel]
    exact ident
  have fin := weightOut_absorb half ser hcol
    (weight_mul P.dat j (pow0 _) (weightOut_mono (by omega) hG₀) hcol)
  refine fun x y => (fin x y).trans ?_
  have h3 : P.u ^ M * P.u ^ (-(D₁₁ + M + 1)) = P.u ^ (-(D₁₁ + 1)) := by
    rw [← Real.rpow_add hu0]
    congr 1
    ring
  rw [h3]
  exact weightOut_pow hu1 (by linarith) (by linarith)

end AndersonEdge
