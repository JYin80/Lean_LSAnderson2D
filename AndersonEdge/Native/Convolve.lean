module

public import AndersonEdge.Native.Moment

/-!
# The rows of the moments at a site and at its label

§24.1 [sub:native-legs-1]: the second line of (15.2) [eq:labels]. The error of a row at the order
`j` is estimated by convolution, so that the spacing of the labels does not depend on `j`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

/-! ### Weighted fourth powers of a sum -/

/-- Hölder's inequality for a weighted sum: `(∑ k g)⁴ ≤ (∑ k)³ ∑ k g⁴`. -/
private lemma conv_holder {ι : Type*} (s : Finset ι) {k g : ι → ℝ} (hk : ∀ i, 0 ≤ k i) :
    (∑ i ∈ s, k i * g i) ^ 4 ≤ (∑ i ∈ s, k i) ^ 3 * ∑ i ∈ s, k i * g i ^ 4 := by
  have h0 : 0 ≤ ∑ i ∈ s, k i := Finset.sum_nonneg fun i _ => hk i
  have h1 : (∑ i ∈ s, k i * g i) ^ 2 ≤ (∑ i ∈ s, k i) * ∑ i ∈ s, k i * g i ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => hk i)
      (fun i _ => mul_nonneg (hk i) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
  have h2 : (∑ i ∈ s, k i * g i ^ 2) ^ 2 ≤ (∑ i ∈ s, k i) * ∑ i ∈ s, k i * g i ^ 4 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => hk i)
      (fun i _ => mul_nonneg (hk i) (by positivity)) fun i _ => le_of_eq (by ring)
  calc (∑ i ∈ s, k i * g i) ^ 4 = ((∑ i ∈ s, k i * g i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, k i) * ∑ i ∈ s, k i * g i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, k i) ^ 2 * (∑ i ∈ s, k i * g i ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ (∑ i ∈ s, k i) ^ 2 * ((∑ i ∈ s, k i) * ∑ i ∈ s, k i * g i ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

/-- Convolution in the weighted fourth norm: if the row `c` of `g` has weighted fourth power at
most `v_c M` and `∑ |k_c| v_c ≤ K`, then that of `∑ k_c g_c` is at most `K⁴M`. -/
private lemma conv_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) {ω : κ → ℝ} {k : ι → ℂ}
    {g : ι → κ → ℂ} {v : ι → ℝ} {K M : ℝ} (hω : ∀ y, 0 ≤ ω y) (hv : ∀ c, 1 ≤ v c) (hM : 0 ≤ M)
    (hg : ∀ c, ∑ y ∈ s, ω y * ‖g c y‖ ^ 4 ≤ v c * M) (hK : ∑ c, ‖k c‖ * v c ≤ K) :
    ∑ y ∈ s, ω y * ‖∑ c, k c * g c y‖ ^ 4 ≤ K ^ 4 * M := by
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ c, ‖k c‖ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hAK : A ≤ K := by
    rw [hA]
    exact (Finset.sum_le_sum fun c _ =>
      le_mul_of_one_le_right (norm_nonneg _) (hv c)).trans hK
  have h1 : ∀ y, ‖∑ c, k c * g c y‖ ^ 4 ≤ A ^ 3 * ∑ c, ‖k c‖ * ‖g c y‖ ^ 4 := fun y => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 4).trans ?_
    simp only [norm_mul]
    rw [hA]
    exact conv_holder _ fun c => norm_nonneg _
  calc ∑ y ∈ s, ω y * ‖∑ c, k c * g c y‖ ^ 4
      ≤ ∑ y ∈ s, ω y * (A ^ 3 * ∑ c, ‖k c‖ * ‖g c y‖ ^ 4) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (hω y)
    _ = A ^ 3 * ∑ c, ‖k c‖ * ∑ y ∈ s, ω y * ‖g c y‖ ^ 4 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ A ^ 3 * ∑ c, ‖k c‖ * (v c * M) := by
        gcongr with c _
        exact hg c
    _ = A ^ 3 * ((∑ c, ‖k c‖ * v c) * M) := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]
    _ ≤ K ^ 3 * (K * M) :=
        mul_le_mul (pow_le_pow_left₀ hA0 hAK 3) (mul_le_mul_of_nonneg_right hK hM)
          (mul_nonneg (Finset.sum_nonneg fun c _ =>
            mul_nonneg (norm_nonneg _) (zero_le_one.trans (hv c))) hM)
          (pow_nonneg (hA0.trans hAK) 3)
    _ = K ^ 4 * M := by ring

/-- The weighted mass of a row of `ΔA`: `N` bounds `|Δ_a|v_a` on `R`, the weight changes by at most
the factor `V` along `A`, and `m` is the mass of the rows of `A` in `R`. -/
private lemma conv_kernel {ι : Type*} [Fintype ι] (R : Finset ι) {Δ : ι → ℂ} {A : Matrix ι ι ℂ}
    {v : ι → ℝ} {N V m : ℝ} (hN : 0 ≤ N) (hV : 0 ≤ V) (hv : ∀ c, 0 ≤ v c)
    (hΔ : ∀ a ∈ R, ‖Δ a‖ * v a ≤ N) (hA : ∀ a c, A a c ≠ 0 → v c ≤ V * v a)
    (hm : ∑ a ∈ R, ∑ c, ‖A a c‖ ≤ m) :
    ∑ c, ‖∑ a ∈ R, Δ a * A a c‖ * v c ≤ N * V * m := by
  have h1 : ∀ a c, ‖A a c‖ * v c ≤ ‖A a c‖ * (V * v a) := fun a c => by
    by_cases h : A a c = 0
    · rw [h, norm_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hA a c h) (norm_nonneg _)
  calc ∑ c, ‖∑ a ∈ R, Δ a * A a c‖ * v c
      ≤ ∑ c, (∑ a ∈ R, ‖Δ a‖ * ‖A a c‖) * v c := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (hv c)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_mul _ _).le)
    _ = ∑ a ∈ R, ∑ c, ‖Δ a‖ * (‖A a c‖ * v c) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
    _ ≤ ∑ a ∈ R, ∑ c, N * V * ‖A a c‖ := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c _ => ?_
        calc ‖Δ a‖ * (‖A a c‖ * v c) ≤ ‖Δ a‖ * (‖A a c‖ * (V * v a)) :=
              mul_le_mul_of_nonneg_left (h1 a c) (norm_nonneg _)
          _ = ‖Δ a‖ * v a * (V * ‖A a c‖) := by ring
          _ ≤ N * (V * ‖A a c‖) :=
              mul_le_mul_of_nonneg_right (hΔ a ha) (mul_nonneg hV (norm_nonneg _))
          _ = N * V * ‖A a c‖ := by ring
    _ = N * V * ∑ a ∈ R, ∑ c, ‖A a c‖ := by simp only [Finset.mul_sum]
    _ ≤ N * V * m := mul_le_mul_of_nonneg_left hm (mul_nonneg hN hV)

/-- Two fourth powers whose bases differ by at most `t`: a relative error `15η` and an absolute
error `16η⁻⁴t⁴`. -/
private lemma conv_fourth {p q t η : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hη : 0 < η) (hη1 : η ≤ 1)
    (h : |p - q| ≤ t) : |p ^ 4 - q ^ 4| ≤ 15 * η * p ^ 4 + 16 * (η ^ 4)⁻¹ * t ^ 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have ht : 0 ≤ t := (abs_nonneg _).trans h
  have hx : 0 ≤ 16 * (η ^ 4)⁻¹ * t ^ 4 := by positivity
  rcases le_total t (η * p) with h3 | h3
  · have hu : q ^ 4 ≤ (1 + 15 * η) * p ^ 4 := by
      have e1 : (1 + η) ^ 4 ≤ 1 + 15 * η := by
        have a2 : η ^ 2 ≤ η := pow_le_of_le_one hη.le hη1 (by norm_num)
        have a3 : η ^ 3 ≤ η := pow_le_of_le_one hη.le hη1 (by norm_num)
        have a4 : η ^ 4 ≤ η := pow_le_of_le_one hη.le hη1 (by norm_num)
        calc (1 + η) ^ 4 = 1 + 4 * η + 6 * η ^ 2 + 4 * η ^ 3 + η ^ 4 := by ring
          _ ≤ 1 + 15 * η := by linarith
      calc q ^ 4 ≤ ((1 + η) * p) ^ 4 := pow_le_pow_left₀ hq (by linarith) 4
        _ = (1 + η) ^ 4 * p ^ 4 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right e1 (by positivity)
    have hl : (1 - 4 * η) * p ^ 4 ≤ q ^ 4 := by
      have e1 := one_add_mul_le_pow (show -2 ≤ -η by linarith) 4
      calc (1 - 4 * η) * p ^ 4 ≤ (1 + -η) ^ 4 * p ^ 4 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            push_cast at e1
            linarith
        _ = ((1 + -η) * p) ^ 4 := (mul_pow _ _ _).symm
        _ ≤ q ^ 4 := pow_le_pow_left₀ (mul_nonneg (by linarith) hp) (by linarith) 4
    have hp4 : 0 ≤ η * p ^ 4 := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have hp' : p ≤ t / η := by rwa [le_div_iff₀ hη, mul_comm]
    have ht' : t ≤ t / η := le_div_self ht hη hη1
    have e : (2 * (t / η)) ^ 4 = 16 * (η ^ 4)⁻¹ * t ^ 4 := by
      rw [mul_pow, div_pow]
      ring
    have hp4 : 0 ≤ 15 * η * p ^ 4 := by positivity
    have b1 : p ^ 4 ≤ (2 * (t / η)) ^ 4 := pow_le_pow_left₀ hp (by linarith) 4
    have b2 : q ^ 4 ≤ (2 * (t / η)) ^ 4 := pow_le_pow_left₀ hq (by linarith) 4
    rw [e] at b1 b2
    have := abs_sub_le_of_nonneg_of_le (pow_nonneg hp 4) b1 (pow_nonneg hq 4) b2
    linarith

/-! ### One row in its own weight -/

variable {l : ℕ} [NeZero l]

/-- The scaled distance as a multiple of the periodic max distance. -/
private lemma conv_rho (d : RespData l) (x y : Site l) :
    d.rho x y = (torusDist x y : ℝ) * Real.sqrt d.h := by
  have e : Anderson2D.torusDist x y = torusDist x y := by
    simp only [Anderson2D.torusDist, Anderson2D.cyclicDist, torusDist, cyclicDist]
  rw [RespData.rho, e]

/-- The triangle inequality of the periodic max distance. -/
private lemma conv_tri (a b c : Site l) :
    (torusDist a c : ℝ) ≤ torusDist a b + torusDist b c := by
  have h1 := Anderson2D.Return.transferSquares_torusDist_triangle a b c
  simp only [Anderson2D.torusDist, Anderson2D.cyclicDist] at h1
  simp only [torusDist, cyclicDist]
  exact_mod_cast h1

/-- The periodic max distance is symmetric. -/
private lemma conv_comm (a b : Site l) : (torusDist a b : ℝ) = torusDist b a := by
  have h1 := Anderson2D.Return.transferSquares_torusDist_comm a b
  simp only [Anderson2D.torusDist, Anderson2D.cyclicDist] at h1
  simp only [torusDist, cyclicDist]
  exact_mod_cast h1

/-- The scaled distances are nonnegative. -/
private lemma conv_rho_nonneg (d : RespData l) (x y : Site l) : 0 ≤ d.rho x y := by
  rw [conv_rho]
  positivity

/-- The weights `1 + ρ` are submultiplicative. -/
private lemma conv_rho_mul (d : RespData l) (x c y : Site l) :
    1 + d.rho x y ≤ (1 + d.rho x c) * (1 + d.rho c y) := by
  have h1 : d.rho x y ≤ d.rho x c + d.rho c y := by
    rw [conv_rho, conv_rho, conv_rho, ← add_mul]
    exact mul_le_mul_of_nonneg_right (conv_tri x c y) (Real.sqrt_nonneg _)
  linarith [mul_nonneg (conv_rho_nonneg d x c) (conv_rho_nonneg d c y)]

/-- One row of the moment is at most the supremum over the rows. -/
private lemma conv_row_le (d : RespData l) (hG : ∀ x y, d.G x y = d.G y x) (j : ℕ) (x : Site l) :
    rowF d j x ≤ d.J j := by
  have hD : ∀ a, d.D a x = d.D x a := fun a => by
    simp only [RespData.D, RespData.C, of_apply, norm_mul]
    rw [hG a x]
    ring
  have e : rowF d j x = ∑ b, d.mass b * d.rho x b ^ (2 * j) * d.D x b ^ 2 := by
    rw [rowF]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hD, conv_rho d a x, conv_rho d x a, conv_comm]
  rw [e, RespData.J]
  exact le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * j) * d.D a b ^ 2)
    (Finite.bddAbove_range _) x

/-- One row of `G` in the weight centered at its own site: the sum is at most `4^j(J₀ + J_j)` times
`(y_b/y_x)²`, in the normalization of the row `x`, §24.1 [sub:native-legs-1]. -/
theorem natConv_row {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (hG : ∀ x y, d.G x y = d.G y x) (j : ℕ) (x b : Site l) :
    d.m * d.β / d.y x ^ 2 * ∑ y, (1 + d.rho b y) ^ (2 * j) * ‖d.G b y‖ ^ 4 ≤
      4 ^ j * (d.J 0 + d.J j) * (d.y b / d.y x) ^ 2 := by
  have hx := hy x
  have hb := hy b
  have h4 : (2 : ℝ) ^ (2 * j) = 4 ^ j := by
    rw [pow_mul]
    norm_num
  have hpow : ∀ y, (1 + d.rho b y) ^ (2 * j) ≤
      4 ^ j * (d.rho b y ^ (2 * 0) + d.rho b y ^ (2 * j)) := fun y => by
      have h0 := conv_rho_nonneg d b y
      refine (add_pow_le zero_le_one h0 (2 * j)).trans ?_
      rw [one_pow, mul_zero, pow_zero, ← h4]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
        (by positivity)
  have hsum : ∑ y, (1 + d.rho b y) ^ (2 * j) * ‖d.G b y‖ ^ 4 ≤
      4 ^ j * ((∑ y, d.rho b y ^ (2 * 0) * ‖d.G b y‖ ^ 4) +
        ∑ y, d.rho b y ^ (2 * j) * ‖d.G b y‖ ^ 4) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpow y) (by positivity)
  have hc : 0 ≤ d.m * d.β / d.y x ^ 2 := by positivity
  have e0 := natMoment_eq d hm hβ hy hG 0 b
  have ej := natMoment_eq d hm hβ hy hG j b
  calc _ ≤ d.m * d.β / d.y x ^ 2 * (4 ^ j * ((∑ y, d.rho b y ^ (2 * 0) * ‖d.G b y‖ ^ 4) +
        ∑ y, d.rho b y ^ (2 * j) * ‖d.G b y‖ ^ 4)) := mul_le_mul_of_nonneg_left hsum hc
    _ = 4 ^ j * (rowF d 0 b + rowF d j b) * (d.y b / d.y x) ^ 2 := by
        rw [e0, ej]
        field_simp
    _ ≤ _ := by
        gcongr
        · exact conv_row_le d hG 0 b
        · exact conv_row_le d hG j b

/-! ### The kernel at the height `h²` in a polynomial weight -/

/-- The scaled distances are at most `hL`. -/
private lemma conv_dist_le (x y : Site l) : (torusDist x y : ℝ) ≤ l := by
  have h1 : ∀ a b : ZMod l, cyclicDist a b ≤ l := fun a b =>
    (min_le_left _ _).trans (ZMod.val_lt _).le
  exact_mod_cast (max_le (h1 _ _) (h1 _ _) : torusDist x y ≤ l)

/-- The powers of `δ` in §24.1 [sub:native-legs-1] through `r = δ^{1/4}`: `δ = r⁴`, `√δ = r²`,
`r ≤ δ^{1/8}` and `r ≤ 1/20`. -/
private lemma conv_delta {B T δ : ℝ} (hB : 1 ≤ B) (hT : 16 ≤ T) (hδ : δ = labSpace B T) :
    ∃ r : ℝ, r = Real.exp (-(B * T) / 4) ∧ 0 < r ∧ r ≤ 1 / 20 ∧
      Real.sqrt δ = r ^ 2 ∧ δ = r ^ 4 ∧ r ≤ δ ^ (1 / 8 : ℝ) := by
  have hBT : T ≤ B * T := le_mul_of_one_le_left (by linarith) hB
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-(B * T) / 4) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr4 : δ = r ^ 4 := by
    rw [hδ, labSpace, hr, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  refine ⟨r, hr, hr0, ?_, ?_, hr4, ?_⟩
  · have h1 : r ≤ (Real.exp 4)⁻¹ := by
      rw [hr, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : (20 : ℝ) ≤ Real.exp 4 := by
      have h3 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [h3]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4)
      norm_num
    rw [one_div]
    exact h1.trans (inv_anti₀ (by norm_num) h2)
  · rw [hr4, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
  · rw [hδ, labSpace, ← Real.exp_mul, hr]
    exact Real.exp_le_exp.2 (by linarith)

/-- The sizes for the convolution, for a fixed number `K` and the order `j`: the powers of `u` that
occur are at most `e^T`, and for `r = e^{−BT/4}` and `h|x − x'| ≤ 3r²` the difference of two rows of
`G⁰` is at most `e^T r` in the weight `(1 + h|x − z|)^{2j}` at distance at least `2r` from `x`. -/
private lemma conv_sizes (κ B K : ℝ) (hκ : 0 ≤ κ) (hB : 0 ≤ B) (j : ℕ) : ∃ C ε : ℝ, 0 < C ∧
    0 < ε ∧ ∀ (l : ℕ) [NeZero l] (u h E T : ℝ) (Z : Site l → ℝ), NatScale ε l u h E T →
    LocalGood h (u ^ κ) 0 (u ^ κ) Z → 16 ≤ u ∧ 16 ≤ T ∧ K ≤ T ∧
      (2 * u ^ κ) ^ (2 * j) ≤ Real.exp T ∧ (∀ x y, ‖natG0 h E Z x y‖ ≤ u ^ C) ∧
      4 ^ j * (2 * u ^ C) ≤ Real.exp T ∧ u ^ C * u ^ (-(1 / ε)) ≤ 1 / 16 ∧
      ∀ r : ℝ, r = Real.exp (-(B * T) / 4) → r ≤ 1 / 20 → ∀ x x' : Site l,
        h * torusDist x x' ≤ 3 * r ^ 2 →
          (∀ z, 2 * r ≤ h * torusDist x z → ‖natG0 h E Z x z - natG0 h E Z x' z‖ *
            (1 + h * torusDist x z) ^ (2 * j) ≤ Real.exp T * r) ∧
          (h * torusDist x x' ≤ 3 * r ^ 4 → ∀ b, 2 * r ^ 2 < h * torusDist x b →
            ‖natG0 h E Z x b - natG0 h E Z x' b‖ ≤ Real.exp T * r ^ 2) := by
  obtain ⟨C₁, hC₁, H₁⟩ := restart_modulus_entry
  obtain ⟨C₀, ε₀, hC₀, hε₀, H₀⟩ := natG0_decay κ hκ
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 16 + |K| + 8 * C₁ + (3 * κ + 3 + (C₀ + 3) * (2 * j)) +
    (κ + 1) * (2 * j) + (C₀ + 1 + j) + 14 * j + B / 4 := ⟨_, rfl⟩
  have k₁ : 0 ≤ (C₀ + 3) * (2 * (j : ℝ)) := by positivity
  have k₂ : 0 ≤ (κ + 1) * (2 * (j : ℝ)) := by positivity
  have k₃ := abs_nonneg K
  have hq0 : 0 < q := by rw [hq]; positivity
  have hε : 0 < min ε₀ (1 / q) := lt_min hε₀ (one_div_pos.2 hq0)
  refine ⟨C₀, _, hC₀, hε, fun l _ u h E T Z hs hZ => ?_⟩
  have hq1 : q ≤ 1 / min ε₀ (1 / q) := by
    have h1 := one_div_le_one_div_of_le hε (min_le_right ε₀ (1 / q))
    rwa [one_div_one_div] at h1
  have hqu : q ≤ u := hq1.trans hs.large
  have hu16 : 16 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hT0 : 0 ≤ T := (pos_of_mul_pos_right (zero_lt_one.trans_le (hΛ.trans hs.log_small)) hε.le).le
  have hqT : q * Real.log u ≤ T := by
    have h1 := hs.log_small.trans (mul_le_mul_of_nonneg_right (min_le_right ε₀ (1 / q)) hT0)
    rwa [one_div_mul_eq_div, le_div_iff₀' hq0] at h1
  have hqT' : q ≤ T := (le_mul_of_one_le_right hq0.le hΛ).trans hqT
  have hTu : T ≤ u := by
    have h1 : 1 / q ≤ 1 := by rw [div_le_one hq0]; linarith
    exact hs.clock.trans (mul_le_of_le_one_left hu0.le ((min_le_right _ _).trans h1))
  have hpow : ∀ p : ℝ, p ≤ q → u ^ p ≤ Real.exp T := fun p hp => by
    rw [Real.rpow_def_of_pos hu0]
    refine Real.exp_le_exp.2 (le_trans ?_ hqT)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hp (zero_le_one.trans hΛ)
  have hnat : ∀ (p : ℝ) (n : ℕ), (u ^ p) ^ n = u ^ (p * n) := fun p n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
  have hh := hs.base.mesh.1
  have hκ1 : 1 ≤ u ^ κ := Real.one_le_rpow hu1 hκ
  have hK0 : 0 < u ^ C₀ := Real.rpow_pos_of_pos hu0 _
  have hdec := H₀ l u h E T Z (hs.mono hε (min_le_left _ _) hT0) hZ
  have hG : ∀ x y, ‖natG0 h E Z x y‖ ≤ u ^ C₀ := fun x y => by
    refine (hdec x y).trans ?_
    refine mul_le_of_le_one_right hK0.le (Real.exp_le_one_iff.2 ?_)
    exact neg_nonpos.2 (mul_nonneg (Real.rpow_nonneg hu0.le _)
      (mul_nonneg hh.le (Nat.cast_nonneg _)))
  refine ⟨hu16, by linarith, by linarith [le_abs_self K], ?_, hG, ?_, ?_,
    fun r hr hr20 x x' hd => ?_⟩
  · have h1 : 2 * u ^ κ ≤ u ^ (κ + 1) := by
      rw [Real.rpow_add hu0, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine (pow_le_pow_left₀ (by positivity) h1 (2 * j)).trans ?_
    rw [hnat]
    refine hpow _ ?_
    push_cast
    linarith
  · have h1 : (4 : ℝ) ^ j ≤ u ^ j := pow_le_pow_left₀ (by norm_num) (by linarith) j
    calc (4 : ℝ) ^ j * (2 * u ^ C₀) ≤ u ^ j * (u * u ^ C₀) := by gcongr; linarith
      _ = u ^ (C₀ + 1 + j) := by
          rw [Real.rpow_add hu0, Real.rpow_add hu0, Real.rpow_one, Real.rpow_natCast]
          ring
      _ ≤ Real.exp T := hpow _ (by linarith)
  · rw [← Real.rpow_add hu0]
    have h1 : u ^ (C₀ + -(1 / min ε₀ (1 / q))) ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact (h1.trans (inv_anti₀ (by norm_num) hu16)).trans_eq (one_div 16).symm
  -- the modulus of the kernel, with a bound `s²` of the scaled distance of the two rows
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr2 : r ^ 2 ≤ (1 / 20) ^ 2 := pow_le_pow_left₀ hr0.le hr20 2
  have hd16 : h * torusDist x x' ≤ 1 / 16 := by linarith
  have hU : UnitHeight h (u ^ κ) 0 (u ^ κ) 1 Z fun _ => ((h ^ 2 : ℝ) : ℂ) * Complex.I := by
    refine ⟨⟨hκ1, hκ1, le_rfl, le_rfl, zero_le_one⟩, hZ, fun _ => ?_, fun _ => ?_⟩
    · rw [norm_mul, Complex.norm_I, mul_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg h)]
    · rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hmod : ∀ s : ℝ, 0 ≤ s → h * torusDist x x' ≤ 3 * s ^ 2 → ∀ z,
      2 * s ≤ h * torusDist x z →
        ‖natG0 h E Z x z - natG0 h E Z x' z‖ ≤ u ^ (3 * κ + 3) * s := by
    intro s hs0 hds z hz
    have hsq : Real.sqrt (h * torusDist x x' + 0) ≤ 2 * s := by
      rw [add_zero]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      linarith [sq_nonneg s, mul_pow 2 s 2]
    have h1 := (H₁ l u h E (u ^ κ) 0 (u ^ κ) 1 Z _ hs.base hU x x' hd16).2 z (hsq.trans hz)
    unfold natG0
    refine h1.trans ?_
    have e3 : u ^ (3 * κ + 3) = (u ^ κ) ^ 3 * u ^ 3 := by
      rw [hnat, Real.rpow_add hu0, ← Real.rpow_natCast u 3]
      push_cast
      ring_nf
    rw [e3]
    obtain ⟨v, hv⟩ : ∃ v, v = u ^ κ := ⟨_, rfl⟩
    rw [← hv] at hκ1 ⊢
    have hv0 : 0 ≤ v := zero_le_one.trans hκ1
    have h3 : v * (v + 1) ^ 2 * u ^ 2 ≤ 4 * (v ^ 3 * u ^ 2) := by
      have : (v + 1) ^ 2 ≤ (2 * v) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc v * (v + 1) ^ 2 * u ^ 2 ≤ v * (2 * v) ^ 2 * u ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hv0) (sq_nonneg u)
        _ = 4 * (v ^ 3 * u ^ 2) := by ring
    have h4 : 8 * C₁ ≤ u := by linarith
    calc C₁ * (v * (v + 1) ^ 2 * u ^ 2) * Real.sqrt (h * torusDist x x' + 0)
        ≤ C₁ * (4 * (v ^ 3 * u ^ 2)) * (2 * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hC₁.le) hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 8 * C₁ * (v ^ 3 * u ^ 2) * s := by ring
      _ ≤ u * (v ^ 3 * u ^ 2) * s := by gcongr
      _ = v ^ 3 * u ^ 3 * s := by ring
  refine ⟨fun z hz => ?_, fun hd4 b hb => ?_⟩
  · obtain ⟨R, hR⟩ : ∃ R, R = h * (torusDist x z : ℝ) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := hR ▸ mul_nonneg hh.le (Nat.cast_nonneg _)
    rw [← hR]
    rcases le_total R (u ^ (C₀ + 2)) with hRs | hRs
    · -- a polynomial distance: the modulus
      have h1 : 1 + R ≤ u ^ (C₀ + 3) := by
        have h2 : 1 ≤ u ^ (C₀ + 2) := Real.one_le_rpow hu1 (by linarith)
        rw [show C₀ + 3 = C₀ + 2 + 1 by ring, Real.rpow_add hu0 (C₀ + 2) 1, Real.rpow_one]
        have h3 := mul_le_mul_of_nonneg_left hu16 (zero_le_one.trans h2)
        linarith
      have h2 : (1 + R) ^ (2 * j) ≤ u ^ ((C₀ + 3) * (2 * j)) := by
        refine (pow_le_pow_left₀ (by linarith) h1 (2 * j)).trans_eq ?_
        rw [hnat]
        push_cast
        ring_nf
      calc _ ≤ u ^ (3 * κ + 3) * r * u ^ ((C₀ + 3) * (2 * j)) :=
            mul_le_mul (hmod r hr0.le hd z hz) h2 (by positivity) (by positivity)
        _ = u ^ (3 * κ + 3 + (C₀ + 3) * (2 * j)) * r := by
            rw [Real.rpow_add hu0 (3 * κ + 3) ((C₀ + 3) * (2 * j))]
            ring
        _ ≤ Real.exp T * r := mul_le_mul_of_nonneg_right (hpow _ (by linarith)) hr0.le
    · -- a larger distance: the decay
      have hC1 : u ^ (-C₀) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
      have hC0 : 0 ≤ u ^ (-C₀) := Real.rpow_nonneg hu0.le _
      have hRu : u ^ 2 ≤ u ^ (-C₀) * R := by
        calc u ^ 2 = u ^ (-C₀) * u ^ (C₀ + 2) := by
              rw [← Real.rpow_add hu0, ← Real.rpow_natCast u 2]
              push_cast
              ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_left hRs hC0
      have hexp : ∀ w : Site l, R - 1 ≤ h * torusDist w z →
          ‖natG0 h E Z w z‖ ≤ u ^ C₀ * (3 * Real.exp (-u ^ 2)) := fun w hw => by
        refine (hdec w z).trans (mul_le_mul_of_nonneg_left ?_ hK0.le)
        have h1 := mul_le_mul_of_nonneg_left hw hC0
        have h2 : Real.exp (-(u ^ (-C₀) * (h * torusDist w z))) ≤
            Real.exp 1 * Real.exp (-u ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        linarith [Real.exp_one_lt_d9]
      have hx' : R - 1 ≤ h * torusDist x' z := by
        have h1 := mul_le_mul_of_nonneg_left (conv_tri x x' z) hh.le
        rw [hR]
        linarith
      have h1 : ‖natG0 h E Z x z - natG0 h E Z x' z‖ ≤ u ^ (C₀ + 1) * Real.exp (-u ^ 2) := by
        refine (norm_sub_le _ _).trans ((add_le_add (hexp x (by rw [← hR]; linarith))
          (hexp x' hx')).trans ?_)
        rw [Real.rpow_add hu0, Real.rpow_one]
        have h2 := mul_le_mul_of_nonneg_right hu16 (mul_pos hK0 (Real.exp_pos (-u ^ 2))).le
        have h3 := mul_pos hK0 (Real.exp_pos (-u ^ 2))
        linarith
      have h2 : (1 + R) ^ (2 * j) ≤ Real.exp (14 * j * T) := by
        have h3 : 1 + R ≤ Real.exp (7 * T) := by
          have h4 : R ≤ Real.exp (6 * T) := by
            rw [hR]
            exact (mul_le_mul_of_nonneg_left (conv_dist_le x z) hh.le).trans hs.side.2
          have h5 : 2 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
          have h6 : 1 ≤ Real.exp (6 * T) := Real.one_le_exp (by linarith)
          rw [show 7 * T = T + 6 * T by ring, Real.exp_add]
          linarith [mul_le_mul_of_nonneg_right h5 (zero_le_one.trans h6)]
        refine (pow_le_pow_left₀ (by linarith) h3 (2 * j)).trans_eq ?_
        rw [← Real.exp_natCast_mul]
        push_cast
        ring_nf
      calc _ ≤ u ^ (C₀ + 1) * Real.exp (-u ^ 2) * Real.exp (14 * j * T) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = u ^ (C₀ + 1) * Real.exp (-u ^ 2 + 14 * j * T) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ Real.exp T * r := by
            rw [hr]
            refine mul_le_mul (hpow _ (by linarith)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
              (Real.exp_pos _).le
            have h3 : (14 * j + B / 4) * T ≤ u * u :=
              mul_le_mul (by linarith) hTu hT0 hu0.le
            linarith [sq u]
  · refine (hmod (r ^ 2) (sq_nonneg r) (by linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring]) b
      hb.le).trans (mul_le_mul_of_nonneg_right (hpow _ (by linarith)) (sq_nonneg r))

/-! ### The state and the perturbation -/

/-- A state at the smallness `ε` is a state at every larger one. -/
private lemma conv_mono {κ ε ε' u h E T σ : ℝ} {Z : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    {D : Site l → ℝ} {d : RespData l} (hε : 0 < ε) (he : ε ≤ ε')
    (hd : NatState κ ε u h E T σ Z U D d) : NatState κ ε' u h E T σ Z U D d := by
  have hu := hd.scale.base.size
  have hT : 0 ≤ T :=
    (mul_nonneg_iff_of_pos_left hε).1 ((Real.log_nonneg hu).trans hd.scale.log_small)
  exact { hd with
    scale := hd.scale.mono hε he hT
    small := ⟨hd.small.1, hd.small.2.trans (Real.rpow_le_rpow_of_exponent_le hu
      (neg_le_neg (one_div_le_one_div_of_le hε he)))⟩ }

/-- The hopping matrix is symmetric. -/
private lemma conv_hop : (Anderson2D.hopping l)ᵀ = Anderson2D.hopping l := by
  ext a b
  have h₁ : ∀ e : Site l, (a = b + e) ↔ (b = a - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (a = b - e) ↔ (b = a + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [transpose_apply, Anderson2D.hopping, of_apply, h₁, h₂]
  ring

/-- The kernel `G` of a state is symmetric; the operator is real symmetric. -/
private lemma conv_symm {κ ε u h E T σ : ℝ} {Z : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    {D : Site l → ℝ} {d : RespData l} (hd : NatState κ ε u h E T σ Z U D d) (x y : Site l) :
    d.G x y = d.G y x := by
  have hU : Uᵀ = U := by
    ext a b
    have h1 := hd.pert.real.1.apply a b
    rw [transpose_apply, ← h1]
    exact (Complex.conj_eq_iff_im.2 (hd.pert.real.2 b a)).symm
  have hG : (d.G)ᵀ = d.G := by
    rw [hd.res, transpose_nonsing_inv]
    simp only [fieldPencil, respHam, transpose_sub, transpose_add, transpose_smul, transpose_one,
      diagonal_transpose, conv_hop, hU]
  exact congrFun (congrFun hG y) x

/-- The sizes at a state: the entries, `y` and `1/y` are at most `2e^T`, `𝔪β ≤ h²`, and the
scaled distance `ρ` is at most `h|x − y|`. -/
private lemma conv_facts {κ ε u h E T σ : ℝ} {Z : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    {D : Site l → ℝ} {d : RespData l} (hd : NatState κ ε u h E T σ Z U D d) :
    0 < d.m ∧ (∀ x, 0 < d.y x) ∧ (∀ x z, ‖d.G x z‖ ≤ 2 * Real.exp T) ∧
      (∀ x, d.y x ≤ 2 * Real.exp T) ∧ (∀ x, (d.y x)⁻¹ ≤ 2 * Real.exp T) ∧ d.m * d.β ≤ h ^ 2 ∧
      ∀ x y, d.rho x y ≤ h * torusDist x y := by
  have hu1 := hd.scale.base.size
  have hu0 : 0 < u := by linarith
  have hh := hd.scale.base.mesh.1
  have hy : ∀ x, 0 < d.y x := fun x => hd.root.2.2 x
  have hG : ∀ x z, ‖d.G x z‖ ≤ 2 * Real.exp T := fun x z =>
    (le_add_of_nonneg_right (one_div_pos.2 (hy x)).le).trans (hd.cap x z)
  refine ⟨by rw [hd.mass]; exact hu0, hy, hG, fun x => ?_, fun x => ?_, ?_, fun x y => ?_⟩
  · have h3 : d.y x = (d.G x x).im := by rw [RespData.y, hd.root.2.1 x, hd.res]
    rw [h3]
    exact (Complex.im_le_norm _).trans (hG x x)
  · rw [← one_div]
    linarith [hd.cap x x, norm_nonneg (d.G x x)]
  · rw [hd.mass]
    calc u * d.β ≤ u * (h ^ 2 / u) := mul_le_mul_of_nonneg_left hd.width.2 hu0.le
      _ = h ^ 2 := by field_simp
  · rw [conv_rho, mul_comm h]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Real.sqrt_le_left hh.le, RespData.h, hd.mass]
    exact (div_le_self hd.width.1.le hu1).trans
      (hd.width.2.trans (div_le_self (sq_nonneg h) hu1))

/-- A point at cyclic distance at most `n` from `a` lies in the window of `2n + 1` points that
starts at `a − n`. -/
private lemma conv_window {a b : ZMod l} {n : ℕ} (h : cyclicDist a b ≤ n) :
    ∃ i < 2 * n + 1, a - (n : ZMod l) + (i : ZMod l) = b := by
  rcases min_le_iff.1 h with h | h
  · refine ⟨n - (a - b).val, by omega, ?_⟩
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    ring
  · refine ⟨n + (b - a).val, by omega, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    ring

/-- The rows of `W` in the scaled ball of radius `4r` have mass at most `9e^{2T}r`. -/
private lemma conv_ball {T h r : ℝ} {W : Matrix (Site l) (Site l) ℂ} (hh : 0 < h) (hr : h ≤ r)
    (hr20 : r ≤ 1 / 20) (hl : 2 ≤ h * l)
    (hW : ∀ (x : Site l) (m : ℕ), 1 ≤ m → m ≤ l → h * m ≤ 1 →
      ∑ y ∈ Packet.latBox x m m, ∑ z, ‖W y z‖ ≤ Real.exp (2 * T) * (h * m)) (x : Site l) :
    ∑ a with h * torusDist x a ≤ 4 * r, ∑ c, ‖W a c‖ ≤ Real.exp (2 * T) * (9 * r) := by
  have hr0 : 0 < r := hh.trans_le hr
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊4 * r / h⌋₊ := ⟨_, rfl⟩
  have hn1 : h * n ≤ 4 * r := by
    have h1 : (n : ℝ) ≤ 4 * r / h := hn ▸ Nat.floor_le (by positivity)
    rwa [le_div_iff₀' hh] at h1
  have hm : h * ((2 * n + 1 : ℕ) : ℝ) ≤ 9 * r := by
    push_cast
    linarith
  have hm1 : h * ((2 * n + 1 : ℕ) : ℝ) ≤ 1 := hm.trans (by linarith)
  have hml : 2 * n + 1 ≤ l := by
    have h1 : h * ((2 * n + 1 : ℕ) : ℝ) ≤ h * l := by linarith
    exact_mod_cast le_of_mul_le_mul_left h1 hh
  have hsub : (Finset.univ.filter fun a : Site l => h * torusDist x a ≤ 4 * r) ⊆
      Packet.latBox (x - ((n : ZMod l), (n : ZMod l))) (2 * n + 1) (2 * n + 1) := by
    intro a ha
    have h1 : torusDist x a ≤ n := by
      rw [hn]
      refine Nat.le_floor ?_
      rw [le_div_iff₀' hh]
      exact (Finset.mem_filter.1 ha).2
    obtain ⟨i, hi, ei⟩ := conv_window ((le_max_left _ _).trans h1)
    obtain ⟨k, hk, ek⟩ := conv_window ((le_max_right _ _).trans h1)
    unfold Packet.latBox
    exact Finset.mem_image.2 ⟨(i, k), Finset.mem_product.2 ⟨Finset.mem_range.2 hi,
      Finset.mem_range.2 hk⟩, Prod.ext ei ek⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _).trans ?_
  exact (hW _ _ (by omega) hml hm1).trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)

omit [NeZero l] in
/-- The identity before (24.5) [eq:G36] as a convolution: if `G = G⁰ − G⁰(W + D)G` and `b` is the
only possible point in `S`, the difference of two rows of `G`, with the term of `b`, is that of `G⁰`
minus a combination of the rows of `G`. -/
private lemma conv_split {n : Type*} [Fintype n] [DecidableEq n] {G G₀ W : Matrix n n ℂ}
    {D : n → ℂ} (hG : G = G₀ - G₀ * (W + diagonal D) * G) (x x' y b : n) (S : Finset n)
    (hb : b ∈ S) (hD : ∀ a ∈ S, D a ≠ 0 → a = b) :
    G x y - G x' y + D b * (G₀ x b - G₀ x' b) * G b y = (G₀ x y - G₀ x' y) -
      ∑ c, ((∑ a ∈ Sᶜ, (G₀ x a - G₀ x' a) * (W + diagonal D) a c) +
        ∑ a ∈ S, (G₀ x a - G₀ x' a) * W a c) * G c y := by
  have e : ∀ x, G x y = G₀ x y - ∑ a, G₀ x a * ((W + diagonal D) * G) a y := fun x => by
    have h := congrFun (congrFun hG x) y
    rwa [mul_assoc, Matrix.sub_apply, Matrix.mul_apply] at h
  have hsw : ∀ (R : Finset n) (V : Matrix n n ℂ),
      ∑ c, (∑ a ∈ R, (G₀ x a - G₀ x' a) * V a c) * G c y =
        ∑ a ∈ R, (G₀ x a - G₀ x' a) * (V * G) a y := fun R V => by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => mul_assoc _ _ _
  have hS : ∑ a ∈ S, (G₀ x a - G₀ x' a) * ((W + diagonal D) * G) a y =
      (∑ a ∈ S, (G₀ x a - G₀ x' a) * (W * G) a y) + D b * (G₀ x b - G₀ x' b) * G b y := by
    have h1 : ∑ a ∈ S, (G₀ x a - G₀ x' a) * (D a * G a y) =
        (G₀ x b - G₀ x' b) * (D b * G b y) :=
      Finset.sum_eq_single_of_mem b hb fun a ha hab => by
        have h0 : D a = 0 := by
          by_contra h
          exact hab (hD a ha h)
        rw [h0, zero_mul, mul_zero]
    rw [show D b * (G₀ x b - G₀ x' b) * G b y = (G₀ x b - G₀ x' b) * (D b * G b y) by ring, ← h1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [add_mul, Matrix.add_apply, Matrix.diagonal_mul]
    ring
  have hT := Finset.sum_add_sum_compl S fun a => (G₀ x a - G₀ x' a) * ((W + diagonal D) * G) a y
  have hd : ∑ a, (G₀ x a - G₀ x' a) * ((W + diagonal D) * G) a y =
      (∑ a, G₀ x a * ((W + diagonal D) * G) a y) -
        ∑ a, G₀ x' a * ((W + diagonal D) * G) a y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => sub_mul _ _ _
  simp only [add_mul]
  rw [Finset.sum_add_distrib, hsw, hsw, e x, e x']
  linear_combination hT - hS + hd

/-- One row of `G` in the weight centered at another site: the weighted fourth power is at most
`(1 + ρ_{xc})^{2j}e^{5T}`. -/
private lemma conv_column {κ ε u h E T σ K : ℝ} {Z : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    {D : Site l → ℝ} {d : RespData l} (hd : NatState κ ε u h E T σ Z U D d) (j : ℕ)
    (h0 : d.J 0 ≤ K) (h1 : d.J j ≤ K) (hK : 32 * 4 ^ j * K ≤ T) (s : Finset (Site l))
    (x c : Site l) : ∑ y ∈ s, d.m * d.β / d.y x ^ 2 * d.rho x y ^ (2 * j) * ‖d.G c y‖ ^ 4 ≤
      (1 + d.rho x c) ^ (2 * j) * Real.exp (5 * T) := by
  obtain ⟨hm, hy, -, hy2, hyi, -, -⟩ := conv_facts hd
  have hβ := hd.width.1
  have hw : 0 ≤ d.m * d.β / d.y x ^ 2 := by positivity
  have hρ := conv_rho_nonneg d
  have hX := Real.exp_pos T
  have hr := natConv_row d hm hβ hy (conv_symm hd) j x c
  have hq : (d.y c / d.y x) ^ 2 ≤ 16 * Real.exp T ^ 4 := by
    have h2 : d.y c / d.y x ≤ 2 * Real.exp T * (2 * Real.exp T) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (hy2 c) (hyi x) (inv_nonneg.2 (hy x).le) (by positivity)
    exact (pow_le_pow_left₀ (div_nonneg (hy c).le (hy x).le) h2 2).trans_eq (by ring)
  have hM : 4 ^ j * (d.J 0 + d.J j) * (d.y c / d.y x) ^ 2 ≤ Real.exp (5 * T) := by
    have e5 : Real.exp (5 * T) = Real.exp T * Real.exp T ^ 4 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      push_cast
      ring_nf
    calc _ ≤ 4 ^ j * (K + K) * (d.y c / d.y x) ^ 2 := by gcongr
      _ = 2 * 4 ^ j * K * (d.y c / d.y x) ^ 2 := by ring
      _ ≤ T / 16 * (d.y c / d.y x) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ Real.exp T / 16 * (16 * Real.exp T ^ 4) := by
          refine mul_le_mul ?_ hq (sq_nonneg _) (by positivity)
          linarith [Real.add_one_le_exp T]
      _ = _ := by rw [e5]; ring
  calc _ ≤ ∑ y ∈ s, (1 + d.rho x c) ^ (2 * j) *
        (d.m * d.β / d.y x ^ 2 * ((1 + d.rho c y) ^ (2 * j) * ‖d.G c y‖ ^ 4)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h2 : d.rho x y ^ (2 * j) ≤ (1 + d.rho x c) ^ (2 * j) * (1 + d.rho c y) ^ (2 * j) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (hρ x y) (by linarith [conv_rho_mul d x c y]) _
        calc _ = d.m * d.β / d.y x ^ 2 * ‖d.G c y‖ ^ 4 * d.rho x y ^ (2 * j) := by ring
          _ ≤ d.m * d.β / d.y x ^ 2 * ‖d.G c y‖ ^ 4 *
              ((1 + d.rho x c) ^ (2 * j) * (1 + d.rho c y) ^ (2 * j)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
    _ = (1 + d.rho x c) ^ (2 * j) *
        (d.m * d.β / d.y x ^ 2 * ∑ y ∈ s, (1 + d.rho c y) ^ (2 * j) * ‖d.G c y‖ ^ 4) := by
        simp only [Finset.mul_sum]
    _ ≤ (1 + d.rho x c) ^ (2 * j) *
        (d.m * d.β / d.y x ^ 2 * ∑ y, (1 + d.rho c y) ^ (2 * j) * ‖d.G c y‖ ^ 4) := by
        have := hρ x c
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hw) (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => ?_
        have := hρ c y
        positivity
    _ ≤ _ := by
        have := hρ x c
        exact mul_le_mul_of_nonneg_left (hr.trans hM) (by positivity)

/-! ### The error by convolution -/

/-- The convolution estimate of the error in (24.5) [eq:G36], for `r = e^{−BT/4}`: for two rows with
`h|x − x'| ≤ 3r²` and columns at distance at least `2r` from `x`, the weighted fourth power of the
error is at most `e^{72T}r⁴`, for every order `j`. -/
private lemma conv_core (κ B KJ : ℝ) (hκ : 0 ≤ κ) (hB : 1 ≤ B) (j : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ r : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l), NatState κ ε u h E T σ Z U D d → δ = labSpace B T →
    h ≤ δ ^ 2 → r = Real.exp (-(B * T) / 4) → d.J 0 ≤ KJ → d.J j ≤ KJ →
      16 ≤ T ∧ 32 * 4 ^ j * |KJ| ≤ T ∧ (4 : ℝ) ^ j ≤ Real.exp T ∧
      ∀ (x x' b : Site l) (s : Finset (Site l)), h * torusDist x x' ≤ 3 * r ^ 2 →
        h * torusDist x b ≤ 4 * r → (∀ b', h * torusDist x b' ≤ 4 * r → D b' ≠ 0 → b' = b) →
        (∀ y ∈ s, 2 * r ≤ h * torusDist x y) →
        ∑ y ∈ s, d.m * d.β / d.y x ^ 2 * d.rho x y ^ (2 * j) *
          ‖d.G x y - d.G x' y + (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z x' b) * d.G b y‖ ^ 4 ≤
            Real.exp (72 * T) * r ^ 4 := by
  obtain ⟨C, ε₁, hC, h₁, H₁⟩ := conv_sizes κ B (32 * 4 ^ j * |KJ|) hκ (by linarith) j
  obtain ⟨ε₂, h₂, H₂⟩ := pertW_mass κ
  have hε : 0 < min ε₁ ε₂ := lt_min h₁ h₂
  refine ⟨_, hε, fun l _ u h E T σ δ r Z U D d hd hδ hhδ hr hJ0 hJ1 => ?_⟩
  have d₁ := conv_mono hε (min_le_left _ _) hd
  have d₂ := conv_mono hε (min_le_right _ _) hd
  obtain ⟨hu, hT, hK, hV, hG0, hin, -, hΔ⟩ := H₁ l u h E T Z d₁.scale d₁.native
  obtain ⟨r', hr', hr0, hr20, -, hr4, -⟩ := conv_delta hB hT hδ
  obtain rfl : r = r' := hr.trans hr'.symm
  have hu0 : 0 < u := by linarith
  have hh := hd.scale.base.mesh.1
  have hC1 : 1 ≤ u ^ C := Real.one_le_rpow (by linarith) hC.le
  have h4j : (4 : ℝ) ^ j ≤ Real.exp T := by
    refine le_trans ?_ hin
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨hT, hK, h4j, fun x x' b s hx hb hD hs => ?_⟩
  obtain ⟨hm, hy, hcap, -, hyi, hmβ, hρR⟩ := conv_facts hd
  have hβ := hd.width.1
  have hρ := conv_rho_nonneg d
  have hw : 0 ≤ d.m * d.β / d.y x ^ 2 := by have := hy x; positivity
  have hw2 : d.m * d.β / d.y x ^ 2 ≤ h ^ 2 * (4 * Real.exp T ^ 2) := by
    rw [div_eq_mul_inv, ← inv_pow]
    refine mul_le_mul hmβ ?_ (by positivity) (sq_nonneg h)
    exact (pow_le_pow_left₀ (inv_nonneg.2 (hy x).le) (hyi x) 2).trans_eq (by ring)
  obtain ⟨hΔ1, -⟩ := hΔ r hr hr20 x x' hx
  -- the masses of the perturbation
  have hν : ∀ a, ‖d.ν a‖ ≤ 2 * Real.exp T := fun a => by
    rw [hd.root.2.1 a, ← hd.res]
    exact hcap a a
  have hσ1 : σ ≤ 1 := hd.small.2.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.2 (one_div_pos.2 hε).le))
  obtain ⟨W₁, W₂⟩ := H₂ l u h E T σ d.β d.ν U D d₂.scale hd.pert hd.small.1 hσ1 hβ.le hd.width.2 hν
  have hhr : h ≤ r := by
    calc h ≤ δ ^ 2 := hhδ
      _ = r ^ 8 := by rw [hr4]; ring
      _ ≤ r := pow_le_of_le_one hr0.le (by linarith) (by norm_num)
  have W₃ := conv_ball hh hhr hr20 hd.scale.base.side W₂ x
  obtain ⟨W, hW⟩ : ∃ W, W = pertW h d.β d.ν U := ⟨_, rfl⟩
  have hres := natState_resolvent hd
  rw [← hW] at W₁ W₃ hres
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site l),
    S = Finset.univ.filter fun a => h * torusDist x a ≤ 4 * r := ⟨_, rfl⟩
  have hmS : ∀ a, a ∈ S ↔ h * torusDist x a ≤ 4 * r := fun a => by
    rw [hS, Finset.mem_filter, and_iff_right (Finset.mem_univ a)]
  -- the weight changes by a power of `u` along the perturbation
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℝ, v = fun c => (1 + d.rho x c) ^ (2 * j) := ⟨_, rfl⟩
  have hv1 : ∀ c, 1 ≤ v c := fun c => by
    rw [hv]
    exact one_le_pow₀ (by linarith [hρ x c])
  have hκ1 : 1 ≤ u ^ κ := Real.one_le_rpow (by linarith) hκ
  have hstep : ∀ a c, (a = c ∨ U a c ≠ 0) → v c ≤ Real.exp T * v a := fun a c hac => by
    have h1 : h * torusDist a c ≤ u ^ κ := by
      rcases hac with rfl | hac
      · have : torusDist a a = 0 := by simp [torusDist, cyclicDist]
        rw [this, Nat.cast_zero, mul_zero]
        linarith
      · exact not_lt.1 fun h2 => hac (hd.pert.range a c h2)
    have h2 : 1 + d.rho a c ≤ 2 * u ^ κ := by linarith [hρR a c]
    have h3 : 1 + d.rho x c ≤ 2 * u ^ κ * (1 + d.rho x a) := by
      refine (conv_rho_mul d x a c).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (by linarith [hρ x a])
    rw [hv]
    calc (1 + d.rho x c) ^ (2 * j) ≤ (2 * u ^ κ * (1 + d.rho x a)) ^ (2 * j) :=
          pow_le_pow_left₀ (by linarith [hρ x c]) h3 _
      _ = (2 * u ^ κ) ^ (2 * j) * (1 + d.rho x a) ^ (2 * j) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hV (pow_nonneg (by linarith [hρ x a]) _)
  have hstepW : ∀ a c, W a c ≠ 0 → v c ≤ Real.exp T * v a := fun a c h1 => by
    refine hstep a c ?_
    by_contra h2
    rw [not_or, not_not] at h2
    refine h1 ?_
    rw [hW, pertW, Matrix.add_apply, diagonal_apply_ne _ h2.1, h2.2, add_zero]
  have hstepD : ∀ a c, (W + diagonal fun x => ((D x : ℝ) : ℂ)) a c ≠ 0 →
      v c ≤ Real.exp T * v a := fun a c h1 => by
    refine hstep a c ?_
    by_contra h2
    rw [not_or, not_not] at h2
    refine h1 ?_
    rw [hW, pertW, Matrix.add_apply, Matrix.add_apply, diagonal_apply_ne _ h2.1,
      diagonal_apply_ne _ h2.1, h2.2, add_zero, add_zero]
  -- the kernel of the convolution
  obtain ⟨Δ, hΔd⟩ : ∃ Δ : Site l → ℂ, Δ = fun a => natG0 h E Z x a - natG0 h E Z x' a := ⟨_, rfl⟩
  have hout : ∀ a ∈ Sᶜ, ‖Δ a‖ * v a ≤ Real.exp T * r := fun a ha => by
    rw [Finset.mem_compl, hmS, not_le] at ha
    rw [hΔd, hv]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hΔ1 a (by linarith))
    exact pow_le_pow_left₀ (by linarith [hρ x a]) (by linarith [hρR x a]) _
  have hins : ∀ a ∈ S, ‖Δ a‖ * v a ≤ Real.exp T := fun a ha => by
    rw [hmS] at ha
    have h1 : v a ≤ 4 ^ j := by
      have h2 : (2 : ℝ) ^ (2 * j) = 4 ^ j := by
        rw [pow_mul]
        norm_num
      rw [hv, ← h2]
      exact pow_le_pow_left₀ (by linarith [hρ x a]) (by linarith [hρR x a]) _
    have h2 : ‖Δ a‖ ≤ 2 * u ^ C := by
      rw [hΔd]
      exact (norm_sub_le _ _).trans (by linarith [hG0 x a, hG0 x' a])
    calc ‖Δ a‖ * v a ≤ 2 * u ^ C * 4 ^ j :=
          mul_le_mul h2 h1 (zero_le_one.trans (hv1 a)) (by positivity)
      _ ≤ _ := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp T := ⟨_, rfl⟩
  have hX17 : 17 ≤ X := by rw [hX]; linarith [Real.add_one_le_exp T]
  have eX : ∀ n : ℕ, Real.exp (n * T) = X ^ n := fun n => by rw [hX, Real.exp_natCast_mul]
  have e14 : Real.exp (14 * T) = X ^ 14 := by rw [← eX]; norm_num
  have e2 : Real.exp (2 * T) = X ^ 2 := by rw [← eX]; norm_num
  have e5 : Real.exp (5 * T) = X ^ 5 := by rw [← eX]; norm_num
  have e6 : Real.exp (6 * T) = X ^ 6 := by rw [← eX]; norm_num
  have e72 : Real.exp (72 * T) = X ^ 72 := by rw [← eX]; norm_num
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  obtain ⟨k, hk⟩ : ∃ k : Site l → ℂ, k = fun c =>
      (∑ a ∈ Sᶜ, Δ a * (W + diagonal fun x => ((D x : ℝ) : ℂ)) a c) + ∑ a ∈ S, Δ a * W a c :=
    ⟨_, rfl⟩
  have hkm : ∑ c, ‖k c‖ * v c ≤ 2 * X ^ 16 * r := by
    have k1 := conv_kernel Sᶜ (v := v) (by positivity) (Real.exp_pos T).le
      (fun c => zero_le_one.trans (hv1 c)) hout hstepD (m := Real.exp (14 * T))
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _).trans W₁)
    have k2 := conv_kernel S (v := v) (Real.exp_pos T).le (Real.exp_pos T).le
      (fun c => zero_le_one.trans (hv1 c)) hins hstepW (m := Real.exp (2 * T) * (9 * r))
      (by rw [hS]; exact W₃)
    rw [e14, ← hX] at k1
    rw [e2, ← hX] at k2
    have h1 : ∑ c, ‖k c‖ * v c ≤
        (∑ c, ‖∑ a ∈ Sᶜ, Δ a * (W + diagonal fun x => ((D x : ℝ) : ℂ)) a c‖ * v c) +
          ∑ c, ‖∑ a ∈ S, Δ a * W a c‖ * v c := by
      rw [← Finset.sum_add_distrib, hk]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (zero_le_one.trans (hv1 c))
    have h2 : 9 * X ^ 4 ≤ X ^ 16 := by
      calc 9 * X ^ 4 ≤ X * X ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = X ^ 5 := by ring
        _ ≤ X ^ 16 := pow_le_pow_right₀ hX1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 hr0.le
    calc _ ≤ X * r * X * X ^ 14 + X * X * (X ^ 2 * (9 * r)) := h1.trans (add_le_add k1 k2)
      _ = X ^ 16 * r + 9 * X ^ 4 * r := by ring
      _ ≤ 2 * X ^ 16 * r := by linarith
  -- the two parts of the error
  obtain ⟨ω, hω⟩ : ∃ ω : Site l → ℝ,
    ω = fun y => d.m * d.β / d.y x ^ 2 * d.rho x y ^ (2 * j) := ⟨_, rfl⟩
  have hω0 : ∀ y, 0 ≤ ω y := fun y => by
    rw [hω]
    exact mul_nonneg hw (pow_nonneg (hρ x y) _)
  have p1 : ∑ y ∈ s, ω y * ‖∑ c, k c * d.G c y‖ ^ 4 ≤ (2 * X ^ 16 * r) ^ 4 * X ^ 5 := by
    refine conv_sum (g := fun c y => d.G c y) s hω0 hv1 (by positivity) (fun c => ?_) hkm
    have h1 := conv_column hd j (hJ0.trans (le_abs_self _)) (hJ1.trans (le_abs_self _)) hK s x c
    rw [e5] at h1
    rw [hω, hv]
    exact h1
  have p2 : ∑ y ∈ s, ω y * ‖Δ y‖ ^ 4 ≤ 4 * X ^ 18 * r ^ 4 := by
    have h1 : ∀ y ∈ s, ω y * ‖Δ y‖ ^ 4 ≤ h ^ 2 * (4 * X ^ 2) * (X * r) ^ 4 := fun y hys => by
      have h2 := hΔ1 y (hs y hys)
      obtain ⟨R, hR⟩ : ∃ R, R = h * (torusDist x y : ℝ) := ⟨_, rfl⟩
      have hR0 : 0 ≤ R := hR ▸ mul_nonneg hh.le (Nat.cast_nonneg _)
      have h3 : d.rho x y ^ (2 * j) ≤ ((1 + R) ^ (2 * j)) ^ 4 := by
        have h4 : d.rho x y ^ (2 * j) ≤ (1 + R) ^ (2 * j) :=
          pow_le_pow_left₀ (hρ x y) (by linarith [hρR x y]) _
        exact h4.trans (le_self_pow₀ (one_le_pow₀ (by linarith)) (by norm_num))
      rw [← hR, ← hX] at h2
      calc ω y * ‖Δ y‖ ^ 4
          = d.m * d.β / d.y x ^ 2 * (d.rho x y ^ (2 * j) * ‖Δ y‖ ^ 4) := by rw [hω]; ring
        _ ≤ h ^ 2 * (4 * X ^ 2) * (((1 + R) ^ (2 * j)) ^ 4 * ‖Δ y‖ ^ 4) := by
            rw [hX]
            exact mul_le_mul hw2 (mul_le_mul_of_nonneg_right h3 (by positivity))
              (mul_nonneg (pow_nonneg (hρ x y) _) (by positivity)) (by positivity)
        _ = h ^ 2 * (4 * X ^ 2) * (‖Δ y‖ * (1 + R) ^ (2 * j)) ^ 4 := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 4)
              (by positivity)
            rw [hΔd]
            exact h2
    have h5 : (s.card : ℝ) ≤ (l : ℝ) ^ 2 := by
      have h6 := Finset.card_le_univ s
      rw [Fintype.card_prod, ZMod.card] at h6
      rw [sq]
      exact_mod_cast h6
    have h7 : (h * l) ^ 2 ≤ X ^ 12 := by
      refine (pow_le_pow_left₀ (mul_nonneg hh.le (Nat.cast_nonneg l)) hd.scale.side.2 2).trans_eq ?_
      rw [e6]
      ring
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    calc (s.card : ℝ) * (h ^ 2 * (4 * X ^ 2) * (X * r) ^ 4)
        ≤ (l : ℝ) ^ 2 * (h ^ 2 * (4 * X ^ 2) * (X * r) ^ 4) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (h * l) ^ 2 * (4 * X ^ 6 * r ^ 4) := by ring
      _ ≤ X ^ 12 * (4 * X ^ 6 * r ^ 4) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by ring
  have hid : ∀ y, d.G x y - d.G x' y +
      (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z x' b) * d.G b y =
        Δ y - ∑ c, k c * d.G c y := fun y => by
    rw [hk, hΔd]
    exact conv_split hres x x' y b S ((hmS b).2 hb) fun a ha h0 =>
      hD a ((hmS a).1 ha) fun h1 => h0 (by rw [h1, Complex.ofReal_zero])
  have hfin : ∀ y, ω y * ‖Δ y - ∑ c, k c * d.G c y‖ ^ 4 ≤
      8 * (ω y * ‖Δ y‖ ^ 4) + 8 * (ω y * ‖∑ c, k c * d.G c y‖ ^ 4) := fun y => by
    have h1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Δ y) (∑ c, k c * d.G c y)) 4).trans
      (add_pow_le (norm_nonneg _) (norm_nonneg _) 4)
    have h2 := mul_le_mul_of_nonneg_left h1 (hω0 y)
    norm_num at h2
    linarith
  have hω' : ∀ y, d.m * d.β / d.y x ^ 2 * d.rho x y ^ (2 * j) = ω y := fun y => by rw [hω]
  simp only [hid, hω']
  refine (Finset.sum_le_sum fun y _ => hfin y).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e72]
  have q1 : 4 * X ^ 18 ≤ X ^ 69 := by
    calc 4 * X ^ 18 ≤ X * X ^ 18 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = X ^ 19 := by ring
      _ ≤ X ^ 69 := pow_le_pow_right₀ hX1 (by norm_num)
  have q2 : 136 ≤ X ^ 3 := (show (136 : ℝ) ≤ 17 ^ 3 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hX17 3)
  calc _ ≤ 8 * (4 * X ^ 18 * r ^ 4) + 8 * ((2 * X ^ 16 * r) ^ 4 * X ^ 5) := by linarith
    _ = 8 * (4 * X ^ 18) * r ^ 4 + 128 * X ^ 69 * r ^ 4 := by ring
    _ ≤ 8 * X ^ 69 * r ^ 4 + 128 * X ^ 69 * r ^ 4 := by gcongr
    _ = 136 * (X ^ 69 * r ^ 4) := by ring
    _ ≤ X ^ 3 * (X ^ 69 * r ^ 4) := mul_le_mul_of_nonneg_right q2 (by positivity)
    _ = X ^ 72 * r ^ 4 := by ring

omit [NeZero l] in
/-- The quotient of the coefficients of `G(b, y)` before (24.4) [eq:G34]: with entries of `G⁰` at
most `M` and a point `|t| ≤ σ`, `Mσ ≤ 1/16`, the denominator is not zero and the quotient differs
from one by at most `8Mσ`. -/
private lemma conv_quot {M σ t : ℝ} {g g' g₀ : ℂ} (hσ : 0 ≤ σ) (ht : |t| ≤ σ) (hg : ‖g‖ ≤ M)
    (hg' : ‖g'‖ ≤ M) (h₀ : ‖g₀‖ ≤ M) (hM : M * σ ≤ 1 / 16) :
    1 - (t : ℂ) * (g' - g₀) ≠ 0 ∧
      ‖(1 - (t : ℂ) * (g - g₀)) / (1 - (t : ℂ) * (g' - g₀)) - 1‖ ≤ 8 * (M * σ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hg
  have key : ∀ a c : ℂ, ‖a‖ ≤ M → ‖c‖ ≤ M → ‖(t : ℂ) * (a - c)‖ ≤ 2 * (M * σ) := by
    intro a c ha hc
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |t| * ‖a - c‖ ≤ σ * (M + M) :=
          mul_le_mul ht ((norm_sub_le _ _).trans (add_le_add ha hc)) (norm_nonneg _) hσ
      _ = 2 * (M * σ) := by ring
  have hq : 1 / 2 ≤ ‖1 - (t : ℂ) * (g' - g₀)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * (g' - g₀))
    rw [norm_one] at h1
    linarith [key g' g₀ hg' h₀]
  have hq0 : 1 - (t : ℂ) * (g' - g₀) ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨hq0, ?_⟩
  rw [div_sub_one hq0, norm_div, div_le_iff₀ (by linarith)]
  have h2 : 1 - (t : ℂ) * (g - g₀) - (1 - (t : ℂ) * (g' - g₀)) = (t : ℂ) * (g' - g) := by ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 8 * (M * σ) by positivity)
  linarith [key g' g hg' hg, mul_nonneg hM0 hσ]

/-- The cases in the proof of (24.4) [eq:G34] for all columns at once: the error of a row against
the row of its label is a combination of two errors of (24.5) [eq:G36] with the same point `b` and
of a small multiple of the row of `b`. -/
private lemma conv_rows (κ B : ℝ) (hκ : 0 ≤ κ) (hB : 1 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ r : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T σ Z U D d →
    δ = labSpace B T → h ≤ δ ^ 2 → r = Real.exp (-(B * T) / 4) → LabelMap h δ o → ∀ x : Site l,
      h * torusDist x (o x) ≤ 3 * r ^ 2 ∧ ∃ x₁ b : Site l, h * torusDist x x₁ ≤ 3 * r ^ 2 ∧
        h * torusDist x b ≤ 4 * r ∧ (∀ b', h * torusDist x b' ≤ 4 * r → D b' ≠ 0 → b' = b) ∧
        ∀ y, ‖d.G x y - rowCoef h E δ Z D o x * d.G (o x) y‖ ≤
          2 * ‖d.G x y - d.G x₁ y +
            (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z x₁ b) * d.G b y‖ +
          2 * ‖d.G x y - d.G (o x) y +
            (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y‖ +
          Real.exp T * r * ‖d.G b y‖ := by
  classical
  obtain ⟨C, ε, hC, hε, H⟩ := conv_sizes κ B 0 hκ (by linarith) 0
  refine ⟨ε, hε, fun l _ u h E T σ δ r Z U D d o hd hδ hh hr ho x => ?_⟩
  obtain ⟨hu, hT, -, -, hG, -, hM, hN⟩ := H l u h E T Z hd.scale hd.native
  obtain ⟨r', hr', hr0, hr20, hsq, hr4, -⟩ := conv_delta hB hT hδ
  obtain rfl : r = r' := hr.trans hr'.symm
  have hh0 := hd.scale.base.mesh.1
  have hu0 : 0 < u := by linarith
  have hσ := hd.small.1
  have hMσ : u ^ C * σ ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left hd.small.2 (Real.rpow_nonneg hu0.le _)).trans hM
  have hr2 : r ^ 2 ≤ r / 20 := by
    have := mul_le_mul_of_nonneg_left hr20 hr0.le
    linarith [sq r]
  have hr42 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num)
  have hox : h * torusDist x (o x) ≤ 3 * r ^ 4 := hr4 ▸ ho.near hh x
  have hox2 : h * torusDist x (o x) ≤ 3 * r ^ 2 := by linarith
  refine ⟨hox2, ?_⟩
  have huniq : ∀ b, D b ≠ 0 → h * torusDist x b ≤ 4 * r →
      ∀ b', h * torusDist x b' ≤ 4 * r → D b' ≠ 0 → b' = b := by
    intro b hDb hb b' hb' h0
    refine (hd.pert.apart b b' hDb h0 ?_).symm
    have h3 : (torusDist b b' : ℝ) ≤ torusDist x b + torusDist x b' := by
      rw [conv_comm x b]
      exact conv_tri b x b'
    have h4 := mul_le_mul_of_nonneg_left h3 hh0.le
    linarith
  have hEr : 0 ≤ Real.exp T * r := by positivity
  by_cases hp : ∃ b, D b ≠ 0 ∧ h * torusDist x b ≤ 2 * Real.sqrt δ
  · -- a point near `x`: both rows against the row of the point
    obtain ⟨b, hbd⟩ : ∃ b, b = hp.choose := ⟨_, rfl⟩
    have hDb : D b ≠ 0 := hbd ▸ hp.choose_spec.1
    have hb : h * torusDist x b ≤ 2 * r ^ 2 := by
      rw [← hsq, hbd]
      exact hp.choose_spec.2
    have h1 : rowCoef h E δ Z D o x = (1 - (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z b b)) /
        (1 - (D b : ℂ) * (natG0 h E Z (o x) b - natG0 h E Z b b)) := by
      rw [rowCoef, dite_eq_left hp, hbd]
    have hb4 : h * torusDist x b ≤ 4 * r := by linarith
    refine ⟨b, b, by linarith [sq_nonneg r], hb4, huniq b hDb hb4, fun y => ?_⟩
    obtain ⟨q0, q1⟩ := conv_quot hσ (hd.pert.point b) (hG x b) (hG (o x) b) (hG b b) hMσ
    rw [← h1] at q1
    obtain ⟨a, ha⟩ : ∃ a, a = rowCoef h E δ Z D o x := ⟨_, rfl⟩
    rw [← ha] at q1 h1 ⊢
    obtain ⟨p, hp⟩ : ∃ p, p = 1 - (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z b b) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = 1 - (D b : ℂ) * (natG0 h E Z (o x) b - natG0 h E Z b b) := ⟨_, rfl⟩
    have hpq : a * q = p := by rw [h1, hp, hq, div_mul_cancel₀ _ q0]
    obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = d.G x y - d.G b y +
      (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z b b) * d.G b y := ⟨_, rfl⟩
    obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = d.G x y - d.G (o x) y +
      (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y := ⟨_, rfl⟩
    have hid : d.G x y - a * d.G (o x) y = -(a - 1) * e₁ + a * e₂ := by
      rw [hp, hq] at hpq
      rw [he₁, he₂]
      linear_combination (-d.G b y) * hpq
    rw [← he₁, ← he₂]
    have ha1 : ‖a - 1‖ ≤ 1 / 2 := by linarith
    have ha2 : ‖a‖ ≤ 3 / 2 := by
      have := norm_add_le (a - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg]
    have m1 := mul_le_mul_of_nonneg_right ha1 (norm_nonneg e₁)
    have m2 := mul_le_mul_of_nonneg_right ha2 (norm_nonneg e₂)
    linarith [norm_nonneg e₁, norm_nonneg e₂, mul_nonneg hEr (norm_nonneg (d.G b y))]
  · have h1 : rowCoef h E δ Z D o x = 1 := by rw [rowCoef, dite_eq_right hp]
    rw [h1]
    simp only [one_mul]
    by_cases hp4 : ∃ b, D b ≠ 0 ∧ h * torusDist x b ≤ 4 * r
    · -- a point in the ball, not near `x`: its term is small
      obtain ⟨b, hDb, hb⟩ := hp4
      refine ⟨o x, b, hox2, hb, huniq b hDb hb, fun y => ?_⟩
      have k2 : 2 * r ^ 2 < h * torusDist x b := by
        by_contra h2
        exact hp ⟨b, hDb, by rw [hsq]; exact not_lt.1 h2⟩
      have k3 := (hN r hr hr20 x (o x) hox2).2 hox b k2
      have hσ1 : |D b| ≤ 1 := (hd.pert.point b).trans (hd.small.2.trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
          (neg_nonpos.2 (one_div_pos.2 hε).le)))
      have k4 : ‖(D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y‖ ≤
          Real.exp T * r * ‖d.G b y‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc |D b| * ‖natG0 h E Z x b - natG0 h E Z (o x) b‖ ≤ 1 * (Real.exp T * r ^ 2) :=
              mul_le_mul hσ1 k3 (norm_nonneg _) zero_le_one
          _ ≤ Real.exp T * r := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      have k5 := norm_sub_le (d.G x y - d.G (o x) y +
        (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y)
        ((D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y)
      rw [add_sub_cancel_right] at k5
      linarith [norm_nonneg (d.G x y - d.G (o x) y +
        (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y)]
    · -- no point in the ball
      have hD : ∀ b, h * torusDist x b ≤ 4 * r → D b = 0 := fun b hb => by
        by_contra h2
        exact hp4 ⟨b, h2, hb⟩
      have hx0 : h * torusDist x x ≤ 4 * r := by
        have : torusDist x x = 0 := by simp [torusDist, cyclicDist]
        rw [this, Nat.cast_zero, mul_zero]
        positivity
      refine ⟨o x, x, hox2, hx0, fun b' hb' h2 => absurd (hD b' hb') h2, fun y => ?_⟩
      rw [hD x hx0, Complex.ofReal_zero, zero_mul, zero_mul, add_zero]
      linarith [norm_nonneg (d.G x y - d.G (o x) y), mul_nonneg hEr (norm_nonneg (d.G x y))]

/-- The error of (24.4) [eq:G34] outside the strip in the weighted fourth norm: the power of `e^T`
does not depend on the order `j`. -/
theorem natConv_error (κ B KJ : ℝ) (hκ : 3 ≤ κ) (hB : 72 ≤ B) (j : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T σ Z U D d →
    δ = labSpace B T → h ≤ δ ^ 2 → LabelMap h δ o → d.J 0 ≤ KJ → d.J j ≤ KJ → ∀ x : Site l,
      d.m * d.β / d.y x ^ 2 * ∑ y with 10 * δ ^ (1 / 8 : ℝ) < h * torusDist x y,
        d.rho x y ^ (2 * j) * ‖d.G x y - rowCoef h E δ Z D o x * d.G (o x) y‖ ^ 4 ≤
          Real.exp ((76 - B) * T) := by
  have hκ0 : 0 ≤ κ := by linarith
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨ε₁, h₁, H₁⟩ := conv_core κ B KJ hκ0 hB1 j
  obtain ⟨ε₂, h₂, H₂⟩ := conv_rows κ B hκ0 hB1
  have hε : 0 < min ε₁ ε₂ := lt_min h₁ h₂
  refine ⟨_, hε, fun l _ u h E T σ δ Z U D d o hd hδ hh ho hJ0 hJ1 x => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (-(B * T) / 4) := ⟨_, rfl⟩
  obtain ⟨hT, hK, h4j, hcore⟩ := H₁ l u h E T σ δ r Z U D d (conv_mono hε (min_le_left _ _) hd)
    hδ hh hr hJ0 hJ1
  obtain ⟨hox, x₁, b, hx₁, hb, hD, hf⟩ := H₂ l u h E T σ δ r Z U D d o
    (conv_mono hε (min_le_right _ _) hd) hδ hh hr ho x
  obtain ⟨r', hr', hr0, hr20, -, -, hr8⟩ := conv_delta hB1 hT hδ
  obtain rfl : r = r' := hr.trans hr'.symm
  obtain ⟨hm, hy, -, -, -, -, hρR⟩ := conv_facts hd
  have hβ := hd.width.1
  have hρ := conv_rho_nonneg d
  obtain ⟨s, hs⟩ : ∃ s : Finset (Site l),
    s = Finset.univ.filter fun y => 10 * δ ^ (1 / 8 : ℝ) < h * torusDist x y := ⟨_, rfl⟩
  have hsr : ∀ y ∈ s, 2 * r ≤ h * torusDist x y := fun y hys => by
    rw [hs, Finset.mem_filter] at hys
    linarith [hys.2]
  have c₁ := hcore x x₁ b s hx₁ hb hD hsr
  have c₂ := hcore x (o x) b s hox hb hD hsr
  have c₃ := conv_column hd j (hJ0.trans (le_abs_self _)) (hJ1.trans (le_abs_self _)) hK s x b
  obtain ⟨ω, hω⟩ : ∃ ω : Site l → ℝ,
    ω = fun y => d.m * d.β / d.y x ^ 2 * d.rho x y ^ (2 * j) := ⟨_, rfl⟩
  have hω0 : ∀ y, 0 ≤ ω y := fun y => by
    have := hy x
    have := hρ x y
    rw [hω]
    positivity
  have hω' : ∀ y, d.m * d.β / d.y x ^ 2 * d.rho x y ^ (2 * j) = ω y := fun y => by rw [hω]
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : Site l → ℂ, e₁ = fun y => d.G x y - d.G x₁ y +
    (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z x₁ b) * d.G b y := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : Site l → ℂ, e₂ = fun y => d.G x y - d.G (o x) y +
    (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y := ⟨_, rfl⟩
  have he₁' : ∀ y, d.G x y - d.G x₁ y +
    (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z x₁ b) * d.G b y = e₁ y := fun y => by rw [he₁]
  have he₂' : ∀ y, d.G x y - d.G (o x) y +
    (D b : ℂ) * (natG0 h E Z x b - natG0 h E Z (o x) b) * d.G b y = e₂ y := fun y => by rw [he₂]
  simp only [hω', he₁'] at c₁
  simp only [hω', he₂'] at c₂
  simp only [hω'] at c₃
  simp only [he₁', he₂'] at hf
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp T := ⟨_, rfl⟩
  have hX17 : 17 ≤ X := by rw [hX]; linarith [Real.add_one_le_exp T]
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have eX : ∀ n : ℕ, Real.exp (n * T) = X ^ n := fun n => by rw [hX, Real.exp_natCast_mul]
  have e5 : Real.exp (5 * T) = X ^ 5 := by rw [← eX]; norm_num
  have e72 : Real.exp (72 * T) = X ^ 72 := by rw [← eX]; norm_num
  rw [e72] at c₁ c₂
  have c₄ : ∑ y ∈ s, ω y * ‖d.G b y‖ ^ 4 ≤ X ^ 6 := by
    have h1 : (1 + d.rho x b) ^ (2 * j) ≤ X := by
      have h2 : (2 : ℝ) ^ (2 * j) = 4 ^ j := by
        rw [pow_mul]
        norm_num
      rw [hX]
      refine le_trans ?_ h4j
      rw [← h2]
      exact pow_le_pow_left₀ (by linarith [hρ x b]) (by linarith [hρR x b]) _
    refine c₃.trans ?_
    rw [e5]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  have hpt : ∀ y, ω y * ‖d.G x y - rowCoef h E δ Z D o x * d.G (o x) y‖ ^ 4 ≤
      1024 * (ω y * ‖e₁ y‖ ^ 4) + 1024 * (ω y * ‖e₂ y‖ ^ 4) +
        8 * (X * r) ^ 4 * (ω y * ‖d.G b y‖ ^ 4) := fun y => by
    have n1 := norm_nonneg (e₁ y)
    have n2 := norm_nonneg (e₂ y)
    have n3 := norm_nonneg (d.G b y)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hf y) 4
    rw [← hX] at h1
    have h2 := add_pow_le (show 0 ≤ 2 * ‖e₁ y‖ + 2 * ‖e₂ y‖ by positivity)
      (show 0 ≤ X * r * ‖d.G b y‖ by positivity) 4
    have h3 := add_pow_le (show 0 ≤ 2 * ‖e₁ y‖ by positivity)
      (show 0 ≤ 2 * ‖e₂ y‖ by positivity) 4
    norm_num only [] at h2 h3
    have h4 : ‖d.G x y - rowCoef h E δ Z D o x * d.G (o x) y‖ ^ 4 ≤
        1024 * ‖e₁ y‖ ^ 4 + 1024 * ‖e₂ y‖ ^ 4 + 8 * (X * r) ^ 4 * ‖d.G b y‖ ^ 4 := by
      rw [mul_pow, mul_pow] at h3
      rw [mul_pow (X * r)] at h2
      linarith
    calc _ ≤ ω y * (1024 * ‖e₁ y‖ ^ 4 + 1024 * ‖e₂ y‖ ^ 4 + 8 * (X * r) ^ 4 * ‖d.G b y‖ ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (hω0 y)
      _ = _ := by ring
  have hE : Real.exp ((76 - B) * T) = X ^ 76 * r ^ 4 := by
    rw [hr, ← eX, ← Real.exp_natCast_mul, ← Real.exp_add]
    push_cast
    ring_nf
  rw [← hs, Finset.mul_sum, hE]
  simp only [← mul_assoc, hω']
  refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have c₅ := mul_le_mul_of_nonneg_left c₄ (show 0 ≤ 8 * (X * r) ^ 4 by positivity)
  have q1 : X ^ 10 ≤ X ^ 72 := pow_le_pow_right₀ hX1 (by norm_num)
  have q2 : 2056 ≤ X ^ 4 := (show (2056 : ℝ) ≤ 17 ^ 4 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hX17 4)
  calc _ ≤ 1024 * (X ^ 72 * r ^ 4) + 1024 * (X ^ 72 * r ^ 4) + 8 * (X * r) ^ 4 * X ^ 6 := by
        linarith
    _ = 2048 * X ^ 72 * r ^ 4 + 8 * X ^ 10 * r ^ 4 := by ring
    _ ≤ 2048 * X ^ 72 * r ^ 4 + 8 * X ^ 72 * r ^ 4 := by gcongr
    _ = 2056 * (X ^ 72 * r ^ 4) := by ring
    _ ≤ X ^ 4 * (X ^ 72 * r ^ 4) := mul_le_mul_of_nonneg_right q2 (by positivity)
    _ = X ^ 76 * r ^ 4 := by ring

/-! ### The rows of the moments -/

/-- The factor `|a_x|⁴y_{o(x)}²/y_x²` of the rows of `J` in §24.1 [sub:native-legs-1] is
`1 + O(g)` if `y_x = |a_x|²y_{o(x)}(1 + O(g))`. -/
private lemma conv_factor {p q α g : ℝ} (hp : 0 < p) (hq : 0 < q) (hα : 1 / 2 ≤ α)
    (hα1 : α ≤ 9 / 4) (hg : 0 ≤ g) (hg1 : g ≤ 1 / 4) (h : |p - α * q| ≤ g * q) :
    |α ^ 2 * q ^ 2 / p ^ 2 - 1| ≤ 40 * g := by
  have h1 := (abs_le.1 h).1
  have hqp : q ≤ 4 * p := by
    have h2 := mul_le_mul_of_nonneg_right hα hq.le
    have h3 := mul_le_mul_of_nonneg_right hg1 hq.le
    linarith
  have h4 : α * q + p ≤ 10 * p := by
    have := mul_le_mul_of_nonneg_right hα1 hq.le
    linarith
  have e : α ^ 2 * q ^ 2 / p ^ 2 - 1 = (α * q - p) * (α * q + p) / p ^ 2 := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (pow_pos hp 2), div_le_iff₀ (pow_pos hp 2), abs_mul,
    abs_sub_comm (α * q) p, abs_of_nonneg (show 0 ≤ α * q + p by positivity)]
  calc |p - α * q| * (α * q + p) ≤ g * (4 * p) * (10 * p) :=
        mul_le_mul (h.trans (mul_le_mul_of_nonneg_left hqp hg)) h4 (by positivity) (by positivity)
    _ = 40 * g * p ^ 2 := by ring

/-- The second line of (15.2) [eq:labels] with `p = T`, at any order `j`: `B ≥ 160` does not depend
on `j` or on the bound of the moments; only the smallness does. -/
theorem natMoment_labels (κ B KJ : ℝ) (hκ : 3 ≤ κ) (hB : 160 ≤ B) (j : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T σ δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (D : Site l → ℝ) (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T σ Z U D d →
    δ = labSpace B T → LabelMap h δ o → d.J 0 ≤ KJ → d.J j ≤ KJ → ∀ x : Site l,
      |rowF d j x - rowF d j (o x)| ≤ T⁻¹ := by
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨ε₁, h₁, H₁⟩ := natConv_error κ B KJ hκ (by linarith) j
  obtain ⟨ε₂, h₂, H₂⟩ := natMoment_strip κ B hB1
  obtain ⟨ε₃, h₃, H₃⟩ := natField_compare κ 22 B hκ (by norm_num) (by linarith)
  obtain ⟨C, ε₄, hC, h₄, H₄⟩ := rowCoef_near_one κ B hκ hB1
  obtain ⟨P, hP⟩ : ∃ P, P = max KJ 1 := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ le_max_right _ _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 114 * 4 ^ j * P + 16 + C := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have h₅ : 0 < 1 / q := one_div_pos.2 hq0
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = min (min ε₁ ε₂) (min (min ε₃ ε₄) (1 / q)) := ⟨_, rfl⟩
  have hε : 0 < ε := hεd ▸ lt_min (lt_min h₁ h₂) (lt_min (lt_min h₃ h₄) h₅)
  have l₁ : ε ≤ ε₁ := hεd ▸ (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : ε ≤ ε₂ := hεd ▸ (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : ε ≤ ε₃ := hεd ▸ ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have l₄ : ε ≤ ε₄ := hεd ▸ ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have l₅ : ε ≤ 1 / q := hεd ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, fun l _ u h E T σ δ Z U D d o hd hδ ho hJ0 hJ1 x => ?_⟩
  have d₄ := conv_mono hε l₄ hd
  have d₅ := conv_mono hε l₅ hd
  -- the sizes
  have h4j : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have hq16 : 16 + C ≤ q := by
    rw [hq]
    linarith [show 0 ≤ 114 * 4 ^ j * P by positivity]
  have hu : q ≤ u := by
    have := d₅.scale.large
    rwa [one_div_one_div] at this
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hqT : q ≤ T := by
    have h1 := hΛ.trans d₅.scale.log_small
    rwa [one_div_mul_eq_div, le_div_iff₀ hq0, one_mul] at h1
  have hT : 16 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hKT : 114 * 4 ^ j * P ≤ T := by linarith
  rcases lt_or_ge (δ ^ 2) h with hh | hh
  · rw [ho.all hh, id, sub_self, abs_zero]
    positivity
  obtain ⟨r, hr, hr0, hr20, -, hr4, hr8⟩ := conv_delta hB1 hT hδ
  have hδ0 : 0 < δ := by rw [hr4]; positivity
  have hr41 : r ^ 4 ≤ r / 3 := by
    have h1 : r ^ 3 ≤ (1 / 20) ^ 3 := pow_le_pow_left₀ hr0.le hr20 3
    have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
    calc r ^ 4 = r * r ^ 3 := by ring
      _ ≤ r / 3 := by linarith
  have hδ1 : δ ≤ 1 := by rw [hr4]; linarith
  have hh0 := hd.scale.base.mesh.1
  obtain ⟨hm, hy, -, -, -, -, -⟩ := conv_facts hd
  have hβ := hd.width.1
  have hρ := conv_rho_nonneg d
  have hsym := conv_symm hd
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp T := ⟨_, rfl⟩
  have hXT : T ≤ X := by rw [hX]; linarith [Real.add_one_le_exp T]
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = Real.exp (-(5 * T)) := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ Real.exp_pos _
  have hgX : g = (X ^ 5)⁻¹ := by
    rw [hg, hX, Real.exp_neg, ← Real.exp_natCast_mul]
    norm_num
  have hgT : g * T * T ≤ 1 := by
    have h1 : T * T ≤ X ^ 5 := by
      calc T * T ≤ X * X := mul_le_mul hXT hXT hT0.le hX0.le
        _ = X ^ 2 := (sq X).symm
        _ ≤ X ^ 5 := pow_le_pow_right₀ hX1 (by norm_num)
    rw [mul_assoc, hgX, inv_mul_le_iff₀ (by positivity), mul_one]
    exact h1
  have hgT1 : g * T ≤ 1 / 16 := by
    have := mul_le_mul_of_nonneg_left hT (mul_pos hg0 hT0).le
    linarith
  have hg1 : g ≤ 1 / 256 := by
    have := mul_le_mul_of_nonneg_left hT hg0.le
    linarith
  -- the coefficient and the field
  obtain ⟨a, ha⟩ : ∃ a, a = rowCoef h E δ Z D o x := ⟨_, rfl⟩
  have ha1 : ‖a - 1‖ ≤ 1 / 4 := by
    have h1 := (H₄ l u h E T σ δ Z U D o d₄.scale d₄.native d₄.pert d₄.small.1 d₄.small.2 hδ x).1
    rw [← ha] at h1
    have h2 := d₅.small.2
    rw [one_div_one_div] at h2
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hu0.le _)).trans ?_)
    rw [← Real.rpow_add hu0]
    have h3 : u ^ (C + -q) ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at h3
    rw [one_div]
    exact h3.trans (inv_anti₀ (by norm_num) (by linarith))
  have ha2 : 3 / 4 ≤ ‖a‖ ∧ ‖a‖ ≤ 5 / 4 := by
    have h1 := (abs_norm_sub_norm_le a 1).trans ha1
    rw [norm_one] at h1
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have hα1 : 1 / 2 ≤ ‖a‖ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) ha2.1 2
    linarith
  have hα2 : ‖a‖ ^ 2 ≤ 9 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg a) ha2.2 2
    linarith
  have hfield := H₃ l u h E T σ δ Z U D d o (conv_mono hε l₃ hd) hδ hh ho x
  rw [← ha, show -((22 - 17) * T) = -(5 * T) by ring, ← hg] at hfield
  have hlam := conv_factor (hy x) (hy (o x)) hα1 hα2 hg0.le (by linarith) hfield
  obtain ⟨lam, hlamd⟩ : ∃ lam, lam = (‖a‖ ^ 2) ^ 2 * d.y (o x) ^ 2 / d.y x ^ 2 := ⟨_, rfl⟩
  rw [← hlamd] at hlam
  -- the four sums over the distant columns
  obtain ⟨s, hs⟩ : ∃ s : Finset (Site l),
    s = Finset.univ.filter fun y => 10 * δ ^ (1 / 8 : ℝ) < h * torusDist x y := ⟨_, rfl⟩
  have hms : ∀ y, y ∈ s ↔ 10 * δ ^ (1 / 8 : ℝ) < h * torusDist x y := fun y => by
    rw [hs, Finset.mem_filter, and_iff_right (Finset.mem_univ y)]
  obtain ⟨w, hw⟩ : ∃ w, w = d.m * d.β / d.y x ^ 2 := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = d.m * d.β / d.y (o x) ^ 2 := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by have := hy x; rw [hw]; positivity
  have hw0' : 0 ≤ w' := by have := hy (o x); rw [hw']; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = w * ∑ y ∈ s, d.rho x y ^ (2 * j) * ‖d.G x y‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = w * ∑ y ∈ s, d.rho x y ^ (2 * j) * ‖a * d.G (o x) y‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = w' * ∑ y ∈ s, d.rho x y ^ (2 * j) * ‖d.G (o x) y‖ ^ 4 := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = w' * ∑ y ∈ s, d.rho (o x) y ^ (2 * j) * ‖d.G (o x) y‖ ^ 4 :=
    ⟨_, rfl⟩
  have hterm : ∀ (z w : Site l) (c : ℂ), 0 ≤ d.rho z w ^ (2 * j) * ‖c‖ ^ 4 := fun z w c =>
    mul_nonneg (pow_nonneg (hρ z w) _) (by positivity)
  have hQ0 : 0 ≤ Q := hQ ▸ mul_nonneg hw0' (Finset.sum_nonneg fun y _ => hterm _ _ _)
  -- the parts in the strip
  have hgs : Real.exp ((7 - B / 4) * T) ≤ g := by
    rw [hg]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hB hT0.le
    linarith
  have hstrip : ∀ z, (∀ y, y ∉ s → h * torusDist z y ≤ 11 * δ ^ (1 / 8 : ℝ)) →
      0 ≤ d.m * d.β / d.y z ^ 2 * ∑ y ∈ sᶜ, d.rho z y ^ (2 * j) * ‖d.G z y‖ ^ 4 ∧
      d.m * d.β / d.y z ^ 2 * ∑ y ∈ sᶜ, d.rho z y ^ (2 * j) * ‖d.G z y‖ ^ 4 ≤ g := fun z hz => by
    have h0 : 0 ≤ d.m * d.β / d.y z ^ 2 := by have := hy z; positivity
    refine ⟨mul_nonneg h0 (Finset.sum_nonneg fun y _ => hterm _ _ _), ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h0) ((H₂ l u h E T σ δ Z U D d
      (conv_mono hε l₂ hd) hδ hh j z).trans hgs)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy' => ?_) fun y _ _ => hterm _ _ _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz y (Finset.mem_compl.1 hy')⟩
  have hδ8 : 0 < δ ^ (1 / 8 : ℝ) := hr0.trans_le hr8
  obtain ⟨A0, A1⟩ := hstrip x fun y hy' => by
    rw [hms, not_lt] at hy'
    linarith
  obtain ⟨A0', A1'⟩ := hstrip (o x) fun y hy' => by
    rw [hms, not_lt] at hy'
    have h1 := mul_le_mul_of_nonneg_left (conv_tri (o x) x y) hh0.le
    have h2 := ho.near hh x
    rw [conv_comm (o x) x] at h1
    rw [hr4] at h2
    linarith
  rw [← hw] at A0 A1
  rw [← hw'] at A0' A1'
  have hJ : rowF d j x = N + w * ∑ y ∈ sᶜ, d.rho x y ^ (2 * j) * ‖d.G x y‖ ^ 4 := by
    rw [natMoment_eq d hm hβ hy hsym j x, hN, ← mul_add, Finset.sum_add_sum_compl, hw]
  have hJ' : rowF d j (o x) =
      Q' + w' * ∑ y ∈ sᶜ, d.rho (o x) y ^ (2 * j) * ‖d.G (o x) y‖ ^ 4 := by
    rw [natMoment_eq d hm hβ hy hsym j (o x), hQ', ← mul_add, Finset.sum_add_sum_compl, hw']
  have hrow : ∀ z, rowF d j z ≤ P := fun z =>
    ((conv_row_le d hsym j z).trans hJ1).trans (hP ▸ le_max_left _ _)
  have hNP : N ≤ P := by linarith [hrow x]
  have hQP' : Q' ≤ P := by linarith [hrow (o x)]
  -- the convolution error
  have hNM : |N - M| ≤ 15 * g * N + 16 * g := by
    have herr := H₁ l u h E T σ δ Z U D d o (conv_mono hε l₁ hd) hδ hh ho hJ0 hJ1 x
    rw [← hs, ← hw, ← ha] at herr
    have h1 : ∀ y, |‖d.G x y‖ ^ 4 - ‖a * d.G (o x) y‖ ^ 4| ≤ 15 * g * ‖d.G x y‖ ^ 4 +
        16 * (g ^ 4)⁻¹ * ‖d.G x y - a * d.G (o x) y‖ ^ 4 := fun y =>
      conv_fourth (norm_nonneg _) (norm_nonneg _) hg0 (by linarith) (abs_norm_sub_norm_le _ _)
    have h2 : (g ^ 4)⁻¹ * Real.exp ((76 - B) * T) ≤ g := by
      have h3 : (g ^ 4)⁻¹ = Real.exp (20 * T) := by
        rw [hg, ← Real.exp_natCast_mul, ← Real.exp_neg]
        push_cast
        ring_nf
      rw [h3, hg, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hB hT0.le
      linarith
    calc |N - M| = w * |∑ y ∈ s, d.rho x y ^ (2 * j) *
          (‖d.G x y‖ ^ 4 - ‖a * d.G (o x) y‖ ^ 4)| := by
          rw [hN, hM, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hw0]
          simp only [mul_sub]
      _ ≤ w * ∑ y ∈ s, (15 * g * (d.rho x y ^ (2 * j) * ‖d.G x y‖ ^ 4) + 16 * (g ^ 4)⁻¹ *
          (d.rho x y ^ (2 * j) * ‖d.G x y - a * d.G (o x) y‖ ^ 4)) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun y _ => ?_)) hw0
          have h3 := pow_nonneg (hρ x y) (2 * j)
          rw [abs_mul, abs_of_nonneg h3]
          exact (mul_le_mul_of_nonneg_left (h1 y) h3).trans_eq (by ring)
      _ = 15 * g * N + 16 * (g ^ 4)⁻¹ * (w * ∑ y ∈ s,
          d.rho x y ^ (2 * j) * ‖d.G x y - a * d.G (o x) y‖ ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hN]
          ring
      _ ≤ 15 * g * N + 16 * (g ^ 4)⁻¹ * Real.exp ((76 - B) * T) := by gcongr
      _ ≤ 15 * g * N + 16 * g := by linarith
  -- the change of the distances
  have h78 : δ ^ (7 / 8 : ℝ) ≤ g := by
    rw [hδ, labSpace, ← Real.exp_mul, hg]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hB hT0.le
    linarith
  have hQQ : |Q' - Q| ≤ 4 ^ j * g * Q := by
    calc |Q' - Q| = w' * |∑ y ∈ s, (d.rho (o x) y ^ (2 * j) - d.rho x y ^ (2 * j)) *
          ‖d.G (o x) y‖ ^ 4| := by
          rw [hQ', hQ, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hw0']
          simp only [sub_mul]
      _ ≤ w' * ∑ y ∈ s, 4 ^ j * g * (d.rho x y ^ (2 * j) * ‖d.G (o x) y‖ ^ 4) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun y hy' => ?_)) hw0'
          have h1 := natMoment_dist d hh0 hδ0 hδ1 hh ho j x y ((hms y).1 hy')
          have h2 := pow_nonneg (hρ x y) (2 * j)
          rw [abs_mul, abs_of_nonneg (show 0 ≤ ‖d.G (o x) y‖ ^ 4 by positivity), ← mul_assoc]
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
          gcongr
      _ = _ := by
          rw [← Finset.mul_sum, hQ]
          ring
  have h4g : 4 ^ j * g ≤ 1 / 2 := by
    have h1 : (4 : ℝ) ^ j ≤ T := by
      have h2 := mul_le_mul_of_nonneg_left hP1 (show (0 : ℝ) ≤ 114 * 4 ^ j by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hg0.le
    linarith
  have hQ2 : Q ≤ 2 * P := by
    have h1 := (abs_le.1 hQQ).1
    have h2 := mul_le_mul_of_nonneg_right h4g hQ0
    linarith
  -- the factor of the row
  have hMQ : M = lam * Q := by
    have h1 : w * ‖a‖ ^ 4 = lam * w' := by
      have := hy x
      have := hy (o x)
      rw [hw, hlamd, hw']
      field_simp
    have h2 : M = w * ‖a‖ ^ 4 * ∑ y ∈ s, d.rho x y ^ (2 * j) * ‖d.G (o x) y‖ ^ 4 := by
      rw [hM, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [norm_mul]
      ring
    rw [h2, h1, hQ, mul_assoc]
  have hMQ' : |M - Q| ≤ 40 * g * Q := by
    rw [hMQ, show lam * Q - Q = (lam - 1) * Q by ring, abs_mul, abs_of_nonneg hQ0]
    exact mul_le_mul_of_nonneg_right hlam hQ0
  -- the sum of the errors
  have t1 : 15 * g * N ≤ 15 * g * P := mul_le_mul_of_nonneg_left hNP (by positivity)
  have t2 : 40 * g * Q ≤ 40 * g * (2 * P) := mul_le_mul_of_nonneg_left hQ2 (by positivity)
  have t3 : 4 ^ j * g * Q ≤ 4 ^ j * g * (2 * P) := mul_le_mul_of_nonneg_left hQ2 (by positivity)
  have t4 : g ≤ 4 ^ j * g * P := by
    have h1 := mul_le_mul h4j hP1 zero_le_one (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hg0.le
    linarith
  have t5 : g * P ≤ 4 ^ j * g * P := by
    have h1 := mul_le_mul_of_nonneg_right h4j (show 0 ≤ g * P by positivity)
    linarith
  have t6 : 4 ^ j * g * P * 114 ≤ T⁻¹ := by
    rw [← one_div, le_div_iff₀ hT0]
    have h1 := mul_le_mul_of_nonneg_left hKT (mul_pos hg0 hT0).le
    linarith
  have hsplit : rowF d j x - rowF d j (o x) = (N - M) + (M - Q) - (Q' - Q) +
      ((w * ∑ y ∈ sᶜ, d.rho x y ^ (2 * j) * ‖d.G x y‖ ^ 4) -
        (w' * ∑ y ∈ sᶜ, d.rho (o x) y ^ (2 * j) * ‖d.G (o x) y‖ ^ 4)) := by
    rw [hJ, hJ']
    ring
  have b1 := abs_le.1 hNM
  have b2 := abs_le.1 hMQ'
  have b3 := abs_le.1 hQQ
  rw [hsplit, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

end AndersonEdge
