module

public import Anderson2D.Stage.UnitFrame
public import Anderson2D.Warm.Column

/-!
# The weights of the fourth moments

The constants `δ_l` and `C_{m'}` of the fourth moments of §14.8 of Proposition 8 [wa:prop], the
inequality for `w_l(u+t)²` with `w_l(u) = (δ_l u)^l`, the injection estimate for
`‖w_l²PD_x‖`, the bounds of the column moments `Y` and `𝓘` by `B₄`, and the bound of `J_{m'}` by
the fourth moments.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Warm

noncomputable section

namespace Anderson2D.Stage

/-! ### The constants -/

/-- The weight constant `δ_l = 4^{−(l+1)}/(M₁(B_* + 3))` with `M₁ = max(1, K₀)`, Proposition 8
[wa:prop], §14.8. -/
def fourth_delta (Bs K₀ : ℝ) (l : ℕ) : ℝ := ((4 : ℝ) ^ (l + 1) * (max 1 K₀ * (Bs + 3)))⁻¹

/-- The constant `C_{m'} = C_J + 2δ_l^{−4l}`, `C_J = B_* + 1`, `l = max(100, ⌈m'/2⌉)`, Proposition 8
[wa:prop], §14.8. -/
def fourth_Cm (Bs K₀ : ℝ) (m' : ℕ) : ℝ :=
  Bs + 1 + 2 * fourth_delta Bs K₀ (max 100 ((m' + 1) / 2)) ^ (-(4 * max 100 ((m' + 1) / 2) : ℤ))

/-- `δ_l > 0`. -/
theorem fourth_delta_pos {Bs : ℝ} (hBs : 0 ≤ Bs) (K₀ : ℝ) (l : ℕ) : 0 < fourth_delta Bs K₀ l := by
  have h1 : 0 < max 1 K₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 : 0 < Bs + 3 := by linarith
  unfold fourth_delta
  positivity

/-- `δ_l ≤ 1`. -/
theorem fourth_delta_le_one {Bs : ℝ} (hBs : 0 ≤ Bs) (K₀ : ℝ) (l : ℕ) :
    fourth_delta Bs K₀ l ≤ 1 := by
  unfold fourth_delta
  refine inv_le_one_of_one_le₀ ?_
  refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ?_
  exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by linarith)

/-- `4^lδ_l = (4M₁(B_* + 3))⁻¹`. -/
theorem fourth_delta_mul (Bs K₀ : ℝ) (l : ℕ) :
    (4 : ℝ) ^ l * fourth_delta Bs K₀ l = (4 * (max 1 K₀ * (Bs + 3)))⁻¹ := by
  unfold fourth_delta
  rw [pow_succ, mul_assoc ((4 : ℝ) ^ l), mul_inv, mul_inv_cancel_left₀
    (pow_ne_zero _ (by norm_num))]

/-! ### The inequality for the weight -/

/-- `(a+b)^n ≤ a^n + b^n + 2^n(a^{n−1}b + ab^{n−1})` for `a, b ≥ 0`, `n ≥ 1`. -/
private theorem fourth_binom {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ n ≤ a ^ n + b ^ n + 2 ^ n * (a ^ (n - 1) * b + a * b ^ (n - 1)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = a ^ (n - 1) * b + a * b ^ (n - 1) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have mid : ∀ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : ℝ) ≤
      (if k = n then a ^ n else 0) + (if k = 0 then b ^ n else 0) + M * (n.choose k : ℝ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hc0 : (0 : ℝ) ≤ M * (n.choose k : ℝ) := mul_nonneg hM0 (Nat.cast_nonneg _)
    by_cases h1 : k = n
    · rw [ite_eq_left h1, ite_eq_right (by omega : k ≠ 0), h1, Nat.sub_self, pow_zero,
        Nat.choose_self]
      rw [h1, Nat.choose_self] at hc0
      push_cast at hc0 ⊢
      linarith
    by_cases h2 : k = 0
    · rw [ite_eq_right h1, ite_eq_left h2, h2, pow_zero, Nat.sub_zero, Nat.choose_zero_right]
      rw [h2, Nat.choose_zero_right] at hc0
      push_cast at hc0 ⊢
      linarith
    rw [ite_eq_right h1, ite_eq_right h2, zero_add, zero_add]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, n = p + 1 + (q + 1) := ⟨n - p - 2, by omega⟩
    have e1 : n - (p + 1) = q + 1 := by omega
    have e2 : n - 1 = p + q + 1 := by omega
    rw [hM, e1, e2]
    rcases le_total a b with h | h
    · have h3 : a ^ (p + 1) * b ^ (q + 1) ≤ a * b ^ (p + q + 1) := by
        calc a ^ (p + 1) * b ^ (q + 1) = a * (a ^ p * b ^ (q + 1)) := by ring
          _ ≤ a * (b ^ p * b ^ (q + 1)) := by gcongr
          _ = a * b ^ (p + q + 1) := by ring
      have : 0 ≤ a ^ (p + q + 1) * b := by positivity
      linarith
    · have h3 : a ^ (p + 1) * b ^ (q + 1) ≤ a ^ (p + q + 1) * b := by
        calc a ^ (p + 1) * b ^ (q + 1) = a ^ (p + 1) * b ^ q * b := by ring
          _ ≤ a ^ (p + 1) * a ^ q * b := by gcongr
          _ = a ^ (p + q + 1) * b := by ring
      have : 0 ≤ a * b ^ (p + q + 1) := by positivity
      linarith
  rw [add_pow, ← hM]
  refine (Finset.sum_le_sum mid).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' (Finset.range (n + 1)) n (fun _ => a ^ n),
    Finset.sum_ite_eq' (Finset.range (n + 1)) 0 (fun _ => b ^ n),
    ite_eq_left (Finset.self_mem_range_succ n), ite_eq_left (Finset.mem_range.2 (Nat.succ_pos n)),
    ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

/-- Proposition 8 [wa:prop], §14.8, with `w_l(u) = (δu)^l`:
`w_l(u+t)² ≤ w_l(u)² + w_l(t)² + 4^lδ[t(1 + w_l(u)²) + u(1 + w_l(t)²)]` for `δ, u, t ≥ 0`,
`l ≥ 1`. -/
theorem fourth_weight_add {l : ℕ} (hl : 1 ≤ l) {δ u t : ℝ} (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (ht : 0 ≤ t) :
    (δ * (u + t)) ^ (2 * l) ≤ (δ * u) ^ (2 * l) + (δ * t) ^ (2 * l) +
      4 ^ l * δ * (t * (1 + (δ * u) ^ (2 * l)) + u * (1 + (δ * t) ^ (2 * l))) := by
  have hn : 1 ≤ 2 * l := by omega
  have ha : 0 ≤ δ * u := mul_nonneg hδ hu
  have hb : 0 ≤ δ * t := mul_nonneg hδ ht
  have hpow : ∀ x : ℝ, 0 ≤ x → x ^ (2 * l - 1) ≤ 1 + x ^ (2 * l) := by
    intro x hx
    rcases le_total x 1 with h | h
    · exact (pow_le_one₀ hx h).trans (le_add_of_nonneg_right (pow_nonneg hx _))
    · exact (pow_le_pow_right₀ h (by omega)).trans (le_add_of_nonneg_left zero_le_one)
  have h := fourth_binom hn ha hb
  rw [← mul_add, show (2 : ℝ) ^ (2 * l) = 4 ^ l by rw [pow_mul]; norm_num] at h
  refine h.trans ?_
  have h1 : (δ * u) ^ (2 * l - 1) * (δ * t) ≤ δ * (t * (1 + (δ * u) ^ (2 * l))) := by
    calc (δ * u) ^ (2 * l - 1) * (δ * t) ≤ (1 + (δ * u) ^ (2 * l)) * (δ * t) :=
          mul_le_mul_of_nonneg_right (hpow _ ha) hb
      _ = δ * (t * (1 + (δ * u) ^ (2 * l))) := by ring
  have h2 : δ * u * (δ * t) ^ (2 * l - 1) ≤ δ * (u * (1 + (δ * t) ^ (2 * l))) := by
    calc δ * u * (δ * t) ^ (2 * l - 1) ≤ δ * u * (1 + (δ * t) ^ (2 * l)) :=
          mul_le_mul_of_nonneg_left (hpow _ hb) ha
      _ = δ * (u * (1 + (δ * t) ^ (2 * l))) := by ring
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) l)
  have e : (4 : ℝ) ^ l * (δ * (t * (1 + (δ * u) ^ (2 * l))) + δ * (u * (1 + (δ * t) ^ (2 * l)))) =
      4 ^ l * δ * (t * (1 + (δ * u) ^ (2 * l)) + u * (1 + (δ * t) ^ (2 * l))) := by ring
  rw [e] at h3
  linarith

/-! ### Weighted `ℓ²` bounds -/

section L2

variable {ι : Type*} [Fintype ι]

/-- The triangle inequality of `ℓ²(c)` in squared form. -/
private theorem fourth_l2_add {c f g : ι → ℝ} (hc : ∀ x, 0 ≤ c x) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hf : ∑ x, c x * f x ^ 2 ≤ A ^ 2) (hg : ∑ x, c x * g x ^ 2 ≤ B ^ 2) :
    ∑ x, c x * (f x + g x) ^ 2 ≤ (A + B) ^ 2 := by
  have hcs : (∑ x, c x * (f x * g x)) ^ 2 ≤ (∑ x, c x * f x ^ 2) * ∑ x, c x * g x ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hc x) (sq_nonneg _))
      (fun x _ => mul_nonneg (hc x) (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
  have h0g : 0 ≤ ∑ x, c x * g x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (sq_nonneg _)
  have hfg : ∑ x, c x * (f x * g x) ≤ A * B := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hA hB) ?_
    rw [mul_pow]
    exact hcs.trans (mul_le_mul hf hg h0g (sq_nonneg _))
  have e : ∑ x, c x * (f x + g x) ^ 2 =
      (∑ x, c x * f x ^ 2) + 2 * (∑ x, c x * (f x * g x)) + (∑ x, c x * g x ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  nlinarith

/-- Minkowski: `‖∑_y λ_yG_y‖² ≤ M²B` in `ℓ²(c)` for `λ ≥ 0`, `∑λ ≤ M`, `‖G_y‖² ≤ B`. -/
private theorem fourth_l2_comb {c lam : ι → ℝ} {G : ι → ι → ℝ} (hc : ∀ x, 0 ≤ c x)
    (hlam : ∀ y, 0 ≤ lam y) {M B : ℝ} (hM : ∑ y, lam y ≤ M) (hB : 0 ≤ B)
    (hG : ∀ y, ∑ z, c z * G y z ^ 2 ≤ B) :
    ∑ z, c z * (∑ y, lam y * G y z) ^ 2 ≤ M ^ 2 * B := by
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun y _ => hlam y).trans hM
  have hpt : ∀ z, (∑ y, lam y * G y z) ^ 2 ≤ M * ∑ y, lam y * G y z ^ 2 := by
    intro z
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := lam)
      (g := fun y => lam y * G y z ^ 2) (fun y _ => hlam y)
      (fun y _ => mul_nonneg (hlam y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))).trans ?_
    exact mul_le_mul_of_nonneg_right hM
      (Finset.sum_nonneg fun y _ => mul_nonneg (hlam y) (sq_nonneg _))
  calc ∑ z, c z * (∑ y, lam y * G y z) ^ 2 ≤ ∑ z, c z * (M * ∑ y, lam y * G y z ^ 2) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hc z)
    _ = M * ∑ y, lam y * ∑ z, c z * G y z ^ 2 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
    _ ≤ M * ∑ y, lam y * B := by
        gcongr with y
        · exact hlam y
        · exact hG y
    _ ≤ M * (M * B) := by
        rw [← Finset.sum_mul]
        gcongr
    _ = M ^ 2 * B := by ring

/-- Schur test: a kernel `K ≥ 0` reversible for `c` with row sums at most `M` has norm at most
`M` on `ℓ²(c)`. -/
private theorem fourth_l2_schur {c : ι → ℝ} {K : ι → ι → ℝ} {g : ι → ℝ} (hc : ∀ x, 0 ≤ c x)
    (hK : ∀ z y, 0 ≤ K z y) (hrev : ∀ z y, c z * K z y = c y * K y z) {M : ℝ}
    (hM : ∀ z, ∑ y, K z y ≤ M) (hM0 : 0 ≤ M) :
    ∑ z, c z * (∑ y, K z y * g y) ^ 2 ≤ M ^ 2 * ∑ y, c y * g y ^ 2 := by
  have hpt : ∀ z, (∑ y, K z y * g y) ^ 2 ≤ M * ∑ y, K z y * g y ^ 2 := by
    intro z
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := fun y => K z y)
      (g := fun y => K z y * g y ^ 2) (fun y _ => hK z y)
      (fun y _ => mul_nonneg (hK z y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))).trans ?_
    exact mul_le_mul_of_nonneg_right (hM z)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hK z y) (sq_nonneg _))
  calc ∑ z, c z * (∑ y, K z y * g y) ^ 2 ≤ ∑ z, c z * (M * ∑ y, K z y * g y ^ 2) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hc z)
    _ = M * ∑ y, (∑ z, c y * K y z) * g y ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        rw [← hrev z y]
        ring
    _ ≤ M * ∑ y, (c y * M) * g y ^ 2 := by
        gcongr with y
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hM y) (hc y)
    _ = M ^ 2 * ∑ y, c y * g y ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring

/-! ### The injection estimate -/

/-- The injection estimate of Proposition 8 [wa:prop], §14.8. `c ≥ 0` is a weight, `D ≥ 0` is
symmetric with
`∑_y c_yD_zy = 1`, `ρ` is a pseudometric and `w_l(u) = (δu)^l`. If at every `x` one has
`‖w_l(ρ_x·)²D_x‖² ≤ B`, `‖D_x‖² ≤ J` and `∑_y c_yD_xyρ_xy ≤ M`, then `‖w_l(ρ_x·)²PD_x‖` is at
most `2√B + 2·4^lδM(√J + √B)`, where `(PD_x)_z = ∑_y c_yD_zyD_xy`. -/
theorem fourth_inject {c : ι → ℝ} {D ρ : ι → ι → ℝ} {l : ℕ} {δ B J M : ℝ} (hl : 1 ≤ l)
    (hδ : 0 ≤ δ) (hc : ∀ x, 0 ≤ c x) (hD0 : ∀ x y, 0 ≤ D x y) (hDs : ∀ x y, D x y = D y x)
    (hrow : ∀ z, ∑ y, c y * D z y = 1) (hρ0 : ∀ x y, 0 ≤ ρ x y) (hρs : ∀ x y, ρ x y = ρ y x)
    (hρt : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hB : ∀ x, ∑ y, c y * (δ * ρ x y) ^ (4 * l) * D x y ^ 2 ≤ B)
    (hJ : ∀ x, ∑ y, c y * D x y ^ 2 ≤ J) (hM : ∀ x, ∑ y, c y * D x y * ρ x y ≤ M) (x : ι) :
    ∑ z, c z * ((δ * ρ x z) ^ (2 * l) * ∑ y, c y * D z y * D x y) ^ 2 ≤
      (2 * √B + 2 * (4 ^ l * δ) * M * (√J + √B)) ^ 2 := by
  obtain ⟨W, hW⟩ : ∃ W : ι → ι → ℝ, W = fun a b => (δ * ρ a b) ^ (2 * l) := ⟨_, rfl⟩
  have hW0 : ∀ a b, 0 ≤ W a b := fun a b => by
    rw [hW]
    exact pow_nonneg (mul_nonneg hδ (hρ0 a b)) _
  have hWs : ∀ a b, W a b = W b a := fun a b => by simp only [hW, hρs a b]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 4 ^ l * δ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun y _ => mul_nonneg
    (mul_nonneg (hc y) (pow_nonneg (mul_nonneg hδ (hρ0 x y)) _)) (sq_nonneg _)) (hB x)
  have hJ0 : 0 ≤ J := le_trans (Finset.sum_nonneg fun y _ => mul_nonneg (hc y) (sq_nonneg _)) (hJ x)
  have hM0 : 0 ≤ M := le_trans (Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hc y) (hD0 x y)) (hρ0 x y)) (hM x)
  -- the weighted column of `D`
  have hWD : ∀ a, ∑ b, c b * (W a b * D a b) ^ 2 ≤ B := fun a => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (hB a)
    rw [hW, show 4 * l = 2 * l * 2 by ring, pow_mul (δ * ρ a b) (2 * l) 2]
    ring
  obtain ⟨T1, hT1⟩ : ∃ T : ι → ℝ, T = fun z => ∑ y, (c y * D z y) * (W x y * D x y) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T : ι → ℝ, T = fun z => ∑ y, (c y * D x y) * (W y z * D y z) := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T : ι → ℝ, T = fun z => ∑ y, (c y * D z y * ρ z y) * D x y := ⟨_, rfl⟩
  obtain ⟨T4, hT4⟩ : ∃ T : ι → ℝ, T = fun z => ∑ y, (c y * D z y * ρ z y) * (W x y * D x y) :=
    ⟨_, rfl⟩
  obtain ⟨T5, hT5⟩ : ∃ T : ι → ℝ, T = fun z => ∑ y, (c y * D x y * ρ x y) * D y z := ⟨_, rfl⟩
  obtain ⟨T6, hT6⟩ : ∃ T : ι → ℝ, T = fun z => ∑ y, (c y * D x y * ρ x y) * (W y z * D y z) :=
    ⟨_, rfl⟩
  -- the weight is moved from `(x, z)` to the two legs
  have hpt : ∀ z, W x z * ∑ y, c y * D z y * D x y ≤
      (T1 z + T2 z) + κ * ((T3 z + T4 z) + (T5 z + T6 z)) := by
    intro z
    have hw : ∀ y, W x z ≤ W x y + W z y +
        κ * (ρ z y * (1 + W x y) + ρ x y * (1 + W z y)) := by
      intro y
      have h1 : W x z ≤ (δ * (ρ x y + ρ y z)) ^ (2 * l) := by
        rw [hW]
        exact pow_le_pow_left₀ (mul_nonneg hδ (hρ0 x z))
          (mul_le_mul_of_nonneg_left (hρt x y z) hδ) _
      refine h1.trans ?_
      have h2 := fourth_weight_add hl hδ (hρ0 x y) (hρ0 y z)
      rw [hρs y z] at h2 ⊢
      rw [hκ, hW]
      exact h2
    have h3 : ∀ y, W x z * (c y * D z y * D x y) ≤
        (c y * D z y) * (W x y * D x y) + (c y * D x y) * (W y z * D y z) +
          κ * (((c y * D z y * ρ z y) * D x y + (c y * D z y * ρ z y) * (W x y * D x y)) +
            ((c y * D x y * ρ x y) * D y z + (c y * D x y * ρ x y) * (W y z * D y z))) := by
      intro y
      have h4 := mul_le_mul_of_nonneg_right (hw y)
        (mul_nonneg (mul_nonneg (hc y) (hD0 z y)) (hD0 x y))
      refine h4.trans (le_of_eq ?_)
      rw [hWs y z, hDs y z]
      ring
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun y _ => h3 y).trans (le_of_eq ?_)
    simp only [hT1, hT2, hT3, hT4, hT5, hT6, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the six norms
  have hsq : ∀ {a b : ℝ}, 0 ≤ b → (a * √b) ^ 2 = a ^ 2 * b := fun hb => by
    rw [mul_pow, Real.sq_sqrt hb]
  have hPrev : ∀ z y, c z * (c y * D z y) = c y * (c z * D y z) := fun z y => by
    rw [hDs y z]
    ring
  have hKrev : ∀ z y, c z * (c y * D z y * ρ z y) = c y * (c z * D y z * ρ y z) := fun z y => by
    rw [hDs y z, hρs y z]
    ring
  have hK0 : ∀ z y, 0 ≤ c y * D z y * ρ z y := fun z y =>
    mul_nonneg (mul_nonneg (hc y) (hD0 z y)) (hρ0 z y)
  have n1 : ∑ z, c z * T1 z ^ 2 ≤ (√B) ^ 2 := by
    have h := fourth_l2_schur (g := fun y => W x y * D x y) hc
      (fun z y => mul_nonneg (hc y) (hD0 z y)) hPrev (M := 1) (fun z => (hrow z).le) zero_le_one
    rw [Real.sq_sqrt hB0, hT1]
    rw [one_pow, one_mul] at h
    exact h.trans (hWD x)
  have n2 : ∑ z, c z * T2 z ^ 2 ≤ (√B) ^ 2 := by
    have h := fourth_l2_comb (lam := fun y => c y * D x y) (G := fun y z => W y z * D y z) hc
      (fun y => mul_nonneg (hc y) (hD0 x y)) (M := 1) (hrow x).le hB0 hWD
    rw [one_pow, one_mul] at h
    rw [Real.sq_sqrt hB0, hT2]
    exact h
  have n3 : ∑ z, c z * T3 z ^ 2 ≤ (M * √J) ^ 2 := by
    have h := fourth_l2_schur (g := fun y => D x y) hc hK0 hKrev (M := M) hM hM0
    rw [hsq hJ0, hT3]
    exact h.trans (mul_le_mul_of_nonneg_left (hJ x) (sq_nonneg _))
  have n4 : ∑ z, c z * T4 z ^ 2 ≤ (M * √B) ^ 2 := by
    have h := fourth_l2_schur (g := fun y => W x y * D x y) hc hK0 hKrev (M := M) hM hM0
    rw [hsq hB0, hT4]
    exact h.trans (mul_le_mul_of_nonneg_left (hWD x) (sq_nonneg _))
  have n5 : ∑ z, c z * T5 z ^ 2 ≤ (M * √J) ^ 2 := by
    have h := fourth_l2_comb (lam := fun y => c y * D x y * ρ x y) (G := fun y z => D y z) hc
      (fun y => hK0 x y) (M := M) (hM x) hJ0 hJ
    rw [hsq hJ0, hT5]
    exact h
  have n6 : ∑ z, c z * T6 z ^ 2 ≤ (M * √B) ^ 2 := by
    have h := fourth_l2_comb (lam := fun y => c y * D x y * ρ x y)
      (G := fun y z => W y z * D y z) hc (fun y => hK0 x y) (M := M) (hM x) hB0 hWD
    rw [hsq hB0, hT6]
    exact h
  have hsJ := Real.sqrt_nonneg J
  have hsB := Real.sqrt_nonneg B
  have n12 := fourth_l2_add hc hsB hsB n1 n2
  have n34 := fourth_l2_add hc (mul_nonneg hM0 hsJ) (mul_nonneg hM0 hsB) n3 n4
  have n56 := fourth_l2_add hc (mul_nonneg hM0 hsJ) (mul_nonneg hM0 hsB) n5 n6
  have n36 := fourth_l2_add hc (add_nonneg (mul_nonneg hM0 hsJ) (mul_nonneg hM0 hsB))
    (add_nonneg (mul_nonneg hM0 hsJ) (mul_nonneg hM0 hsB)) n34 n56
  have nκ : ∑ z, c z * (κ * ((T3 z + T4 z) + (T5 z + T6 z))) ^ 2 ≤
      (κ * (M * √J + M * √B + (M * √J + M * √B))) ^ 2 := by
    have e : ∑ z, c z * (κ * ((T3 z + T4 z) + (T5 z + T6 z))) ^ 2 =
        κ ^ 2 * ∑ z, c z * ((T3 z + T4 z) + (T5 z + T6 z)) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e, mul_pow κ]
    exact mul_le_mul_of_nonneg_left n36 (sq_nonneg _)
  have nall := fourth_l2_add hc (add_nonneg hsB hsB) (mul_nonneg hκ0 (add_nonneg
    (add_nonneg (mul_nonneg hM0 hsJ) (mul_nonneg hM0 hsB))
    (add_nonneg (mul_nonneg hM0 hsJ) (mul_nonneg hM0 hsB)))) n12 nκ
  have e : √B + √B + κ * (M * √J + M * √B + (M * √J + M * √B)) =
      2 * √B + 2 * (4 ^ l * δ) * M * (√J + √B) := by
    rw [hκ]
    ring
  rw [e] at nall
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) nall
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) (hc z)
  · exact mul_nonneg (pow_nonneg (mul_nonneg hδ (hρ0 x z)) _) (Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hc y) (hD0 z y)) (hD0 x y))
  · have h := hpt z
    simp only [hW] at h
    exact h

/-- The injection estimate at `δ = δ_l`, `J = B_* + 2` and `M = M₁ = max(1, K₀)` with `B ≥ 1`:
`‖w_l(ρ_x·)²PD_x‖ ≤ (5/2)√B`, Proposition 8 [wa:prop], §14.8. -/
theorem fourth_inject_delta {c : ι → ℝ} {D ρ : ι → ι → ℝ} {l : ℕ} {Bs K₀ B : ℝ} (hl : 1 ≤ l)
    (hBs : 0 ≤ Bs) (hc : ∀ x, 0 ≤ c x) (hD0 : ∀ x y, 0 ≤ D x y) (hDs : ∀ x y, D x y = D y x)
    (hrow : ∀ z, ∑ y, c y * D z y = 1) (hρ0 : ∀ x y, 0 ≤ ρ x y) (hρs : ∀ x y, ρ x y = ρ y x)
    (hρt : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (hB1 : 1 ≤ B)
    (hB : ∀ x, ∑ y, c y * (fourth_delta Bs K₀ l * ρ x y) ^ (4 * l) * D x y ^ 2 ≤ B)
    (hJ : ∀ x, ∑ y, c y * D x y ^ 2 ≤ Bs + 2)
    (hM : ∀ x, ∑ y, c y * D x y * ρ x y ≤ max 1 K₀) (x : ι) :
    ∑ z, c z * ((fourth_delta Bs K₀ l * ρ x z) ^ (2 * l) * ∑ y, c y * D z y * D x y) ^ 2 ≤
      (5 / 2) ^ 2 * B := by
  have h := fourth_inject (δ := fourth_delta Bs K₀ l) (J := Bs + 2) (M := max 1 K₀) hl
    (fourth_delta_pos hBs K₀ l).le hc hD0 hDs hrow hρ0 hρs hρt hB hJ hM x
  have hM0 : 0 < max 1 K₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hsB : 1 ≤ √B := Real.one_le_sqrt.2 hB1
  have hsJ : √(Bs + 2) ≤ Bs + 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsum : √(Bs + 2) + √B ≤ (Bs + 3) * √B := by
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ Bs + 2 by linarith) hsB
    nlinarith
  have hr : 2 * (4 ^ l * fourth_delta Bs K₀ l) * max 1 K₀ * (√(Bs + 2) + √B) ≤ √B / 2 := by
    have e : 2 * (4 ^ l * fourth_delta Bs K₀ l) * max 1 K₀ * (√(Bs + 2) + √B) =
        (√(Bs + 2) + √B) / (2 * (Bs + 3)) := by
      rw [fourth_delta_mul]
      have h3 : Bs + 3 ≠ 0 := by linarith
      have h4 : max 1 K₀ ≠ 0 := hM0.ne'
      field_simp
      ring
    rw [e, div_le_iff₀ (by linarith)]
    linarith
  have h0 : 0 ≤ 2 * √B +
      2 * (4 ^ l * fourth_delta Bs K₀ l) * max 1 K₀ * (√(Bs + 2) + √B) := by
    have := (fourth_delta_pos hBs K₀ l).le
    positivity
  refine h.trans ?_
  have e : (5 / 2 : ℝ) ^ 2 * B = (5 / 2 * √B) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB0]
  rw [e]
  exact pow_le_pow_left₀ h0 (by linarith) 2

end L2

/-! ### The torus distance in scale units -/

section Dist

variable {l : ℕ} [NeZero l]

private theorem fourth_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem fourth_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  have h1 : ∀ (u : ZMod l) (k : ℤ),
      (u + k).valMinAbs.natAbs ≤ u.valMinAbs.natAbs + k.natAbs := by
    intro u k
    have h := ZMod.natAbs_min_of_le_div_two l (u + k).valMinAbs (u.valMinAbs + k)
      (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
    omega
  rw [fourth_cyclicDist_eq, fourth_cyclicDist_eq, fourth_cyclicDist_eq]
  have h := h1 (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- `ρ_xy = dist(x,y)√h ≥ 0`. -/
theorem fourth_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- `ρ_xy = ρ_yx`. -/
theorem fourth_rho_comm (d : RespData l) (x y : Site l) : d.rho x y = d.rho y x := by
  have h : ∀ a b : ZMod l, cyclicDist a b = cyclicDist b a := fun a b => by
    rw [fourth_cyclicDist_eq, fourth_cyclicDist_eq, ← neg_sub, ZMod.natAbs_valMinAbs_neg]
  have e : torusDist x y = torusDist y x := by rw [torusDist, torusDist, h x.1, h x.2]
  rw [RespData.rho, RespData.rho, e]

/-- The triangle inequality of `ρ`. -/
theorem fourth_rho_triangle (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  have h : torusDist x z ≤ torusDist x y + torusDist y z := by
    have h1 := fourth_cyclicDist_triangle x.1 y.1 z.1
    have h2 := fourth_cyclicDist_triangle x.2 y.2 z.2
    simp only [torusDist]
    omega
  rw [RespData.rho, RespData.rho, RespData.rho, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.sqrt_nonneg _)

/-! ### The column moments of a state -/

/-- At a symmetric `C` with positive masses, `Y = ‖[b]z‖⁴_{4,c}` of the normalized column `z` at
`a` is `∫b⁴D_a² dc`, Proposition 8 [wa:prop], §14.8. -/
theorem fourth_colY_eq (d : RespData l) (hm : 0 < d.m) (hmass : ∀ x, 0 < d.mass x)
    (hC : ∀ x y, d.C x y = d.C y x) (b : Site l → ℝ) (a : Site l) :
    Anderson2D.Warm.colY d 2 b a = ∑ x, d.mass x * b x ^ 4 * d.D a x ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmm : 0 < d.m * d.mass a := mul_pos hm (hmass a)
  have h1 : ‖colZ d a x‖ ^ 2 = d.D a x * d.mass x := by
    have hx := hmass x
    have ha := hmass a
    simp only [colZ, RespData.D, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hmm.le]
    rw [hC x a]
    field_simp
  rw [show 2 * 2 = 2 * 2 from rfl, pow_mul ‖colZ d a x‖ 2 2, h1,
    show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
    show b x ^ (2 * 2) = b x ^ 4 from rfl]
  have hx := (hmass x).ne'
  field_simp

/-- With `b = w_l(ρ_a·)` at `δ = δ_l`: if `∫b⁴D_x² dc ≤ B` at every `x`, `J₀ ≤ B_* + 2` and
`∫D_xyρ_xy dc ≤ M₁`, then `𝓘 ≤ (5/2)B`, Proposition 8 [wa:prop], §14.8. -/
theorem fourth_colI_le (d : RespData l) {l' : ℕ} {Bs K₀ B : ℝ} (hl : 1 ≤ l') (hBs : 0 ≤ Bs)
    (hm : 0 ≤ d.m) (hmass : ∀ x, 0 ≤ d.mass x) (hDs : ∀ x y, d.D x y = d.D y x)
    (hrow : ∀ z, ∑ y, d.P z y = 1) (hM : ∀ x, ∑ y, d.P x y * d.rho x y ≤ max 1 K₀)
    (hB1 : 1 ≤ B)
    (hB : ∀ x, ∑ y, d.mass y * (fourth_delta Bs K₀ l' * d.rho x y) ^ (4 * l') * d.D x y ^ 2 ≤ B)
    (hJ : ∀ x, ∑ y, d.mass y * d.D x y ^ 2 ≤ Bs + 2) (a : Site l) :
    colI d 2 (fun y => (fourth_delta Bs K₀ l' * d.rho a y) ^ l') a ≤ 5 / 2 * B := by
  have hD0 : ∀ x y, 0 ≤ d.D x y := fun x y =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm (hmass x)) (hmass y))
  have hrow' : ∀ z, ∑ y, d.mass y * d.D z y = 1 := hrow
  have hM' : ∀ x, ∑ y, d.mass y * d.D x y * d.rho x y ≤ max 1 K₀ := hM
  have h := fourth_inject_delta (c := d.mass) (D := d.D) (ρ := d.rho) hl hBs hmass hD0 hDs hrow'
    (fourth_rho_nonneg d) (fourth_rho_comm d) (fourth_rho_triangle d) hB1 hB hJ hM' a
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℝ, f = fun x =>
    (fourth_delta Bs K₀ l' * d.rho a x) ^ (2 * l') * d.D a x := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℝ, g = fun x =>
    (fourth_delta Bs K₀ l' * d.rho a x) ^ (2 * l') * ∑ y, d.mass y * d.D x y * d.D a y :=
    ⟨_, rfl⟩
  have hf2 : ∑ x, d.mass x * f x ^ 2 ≤ B := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hB a)
    rw [hf, show 4 * l' = 2 * l' * 2 by ring,
      pow_mul (fourth_delta Bs K₀ l' * d.rho a x) (2 * l') 2]
    ring
  have hg2 : ∑ x, d.mass x * g x ^ 2 ≤ (5 / 2) ^ 2 * B := by
    rw [hg]
    exact h
  have e : colI d 2 (fun y => (fourth_delta Bs K₀ l' * d.rho a y) ^ l') a =
      ∑ x, d.mass x * (f x * g x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : ∑ y, d.P x y * d.D y a = ∑ y, d.mass y * d.D x y * d.D a y :=
      Finset.sum_congr rfl fun y _ => by
        rw [hDs y a]
        rfl
    rw [e1, hDs x a, show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← pow_mul, hf, hg,
      show l' * (2 * 2) = 2 * l' + 2 * l' by ring, pow_add]
    ring
  rw [e]
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hcs : (∑ x, d.mass x * (f x * g x)) ^ 2 ≤
      (∑ x, d.mass x * f x ^ 2) * ∑ x, d.mass x * g x ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hmass x) (sq_nonneg _))
      (fun x _ => mul_nonneg (hmass x) (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hcs.trans ?_)
  refine (mul_le_mul hf2 hg2 (Finset.sum_nonneg fun x _ => mul_nonneg (hmass x) (sq_nonneg _))
    hB0).trans (le_of_eq ?_)
  ring

/-- The displacement line at `j = 1` gives `∫D_xyρ_xy dc ≤ M₁ = max(1, K₀)`, Proposition 8
[wa:prop], §14.8. -/
theorem fourth_displ_le (d : RespData l) {K₀ : ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (h : DisplLine d 1 K₀ n₀ 1) (hP0 : ∀ x z, 0 ≤ d.P x z) (hrow : ∀ x, ∑ z, d.P x z = 1)
    (x : Site l) : ∑ z, d.P x z * d.rho x z ≤ max 1 K₀ := by
  have h1 := h 1 le_rfl hn₀ x
  simp only [pow_one, pKer, rDist, Matrix.of_apply, div_one, Nat.cast_one, one_pow,
    one_mul] at h1
  by_cases hA : ∑ z, d.P x z * d.rho x z ≤ 1
  · exact hA.trans (le_max_left _ _)
  have h2 := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun z => d.P x z)
    (fun z => d.rho x z) (fun z _ => hP0 x z) (hrow x) (fun z _ => fourth_rho_nonneg d x z) 400
  have h3 := le_self_pow₀ (not_le.mp hA).le (show (400 : ℕ) ≠ 0 by norm_num)
  exact (h3.trans (h2.trans h1)).trans (le_max_right _ _)

/-! ### The bound of `J_{m'}` and the reference level `B₄` -/

/-- `J_{m'} ≤ J + δ^{−4l}B` when `m' ≤ 2l`, `J₀ ≤ J` and `∫(δρ)^{4l}D² dc ≤ B`, Proposition 8
[wa:prop], §14.8. -/
theorem fourth_J_le (d : RespData l) {l' m' : ℕ} {δ B J : ℝ} (hmass : ∀ x, 0 ≤ d.mass x)
    (hm' : m' ≤ 2 * l') (hδ : 0 < δ)
    (hB : ∀ a, ∑ b, d.mass b * (δ * d.rho a b) ^ (4 * l') * d.D a b ^ 2 ≤ B)
    (hJ0 : d.J 0 ≤ J) : d.J m' ≤ J + δ ^ (-(4 * l' : ℤ)) * B := by
  have h0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J := fun a => by
    refine le_trans (le_of_eq ?_) (le_trans
      (le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
        (Set.finite_range _).bddAbove a) hJ0)
    simp
  have hz : δ ^ (-(4 * l' : ℤ)) = (δ ^ (4 * l'))⁻¹ := by
    rw [_root_.zpow_neg, show (4 * (l' : ℤ)) = ((4 * l' : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  refine ciSup_le fun a => ?_
  have hpt : ∀ b, d.mass b * d.rho a b ^ (2 * m') * d.D a b ^ 2 ≤
      d.mass b * d.D a b ^ 2 +
        δ ^ (-(4 * l' : ℤ)) * (d.mass b * (δ * d.rho a b) ^ (4 * l') * d.D a b ^ 2) := by
    intro b
    have hr := fourth_rho_nonneg d a b
    have h1 : d.rho a b ^ (2 * m') ≤ 1 + d.rho a b ^ (4 * l') := by
      rcases le_total (d.rho a b) 1 with h | h
      · exact (pow_le_one₀ hr h).trans (le_add_of_nonneg_right (pow_nonneg hr _))
      · exact (pow_le_pow_right₀ h (by omega)).trans (le_add_of_nonneg_left zero_le_one)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hmass b))
      (sq_nonneg (d.D a b))
    refine h2.trans (le_of_eq ?_)
    have h3 : δ ^ (4 * l') ≠ 0 := pow_ne_zero _ hδ.ne'
    rw [hz, mul_pow]
    field_simp
  refine (Finset.sum_le_sum fun b _ => hpt b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (h0 a) (mul_le_mul_of_nonneg_left (hB a) (zpow_nonneg hδ.le _))

end Dist

/-- `B₄ = 1 + 𝔪^{.01}e^{−(s−j₀)} ≥ 1`. -/
theorem fourth_one_le_rowB4 {𝔪 : ℝ} (h𝔪 : 0 ≤ 𝔪) (j₀ s : ℝ) : 1 ≤ rowB4 𝔪 j₀ s :=
  le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg h𝔪 _) (Real.exp_pos _).le)

/-- `B₄ ≤ 2` once `s − j₀ ≥ .01 log 𝔪`. -/
theorem fourth_rowB4_le_two {𝔪 j₀ s : ℝ} (h𝔪 : 0 < 𝔪) (hs : (0.01 : ℝ) * Real.log 𝔪 ≤ s - j₀) :
    rowB4 𝔪 j₀ s ≤ 2 := by
  have h : 𝔪 ^ (0.01 : ℝ) * Real.exp (-(s - j₀)) ≤ 1 := by
    rw [Real.rpow_def_of_pos h𝔪, ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  unfold rowB4
  linarith

/-- The displacement radius `R = max(1, ℓ_{s₀}e^{−(s−s₀)/4})` is `1` once `s ≥ 5s₀`. -/
theorem fourth_capLen_one {𝔟 s : ℝ} (h𝔟 : 0 < 𝔟) (hs : 5 * (dExp * Real.log 𝔟) ≤ s) :
    capLen 𝔟 (dExp * Real.log 𝔟) s = 1 := by
  refine max_eq_left ?_
  rw [Real.rpow_def_of_pos h𝔟, ← Real.exp_add, Real.exp_le_one_iff]
  linarith

end Anderson2D.Stage
