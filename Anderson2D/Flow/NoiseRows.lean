module

public import Anderson2D.Flow.LocalDrift

/-!
# Row estimates of the frozen noise matrices

The identity of the squared noise rows with `D⁽²⁾`, the row estimates (5.20) of the frozen noise
matrices `C`, `N⁰`, `N^ξ`, `N¹` and `C𝒱C`, and the tested noise rows (5.21).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Flow

variable {l : ℕ} [NeZero l]

/-! ### The weights `R_ab = 1 + ρ_ab` -/

/-! The triangle inequality for the cyclic distance. -/

private theorem noise_cyc_add (u v : ZMod l) :
    min (u + v).val (-(u + v)).val ≤ min u.val (-u).val + min v.val (-v).val := by
  rcases le_total u.val (-u).val with hu | hu <;> rcases le_total v.val (-v).val with hv | hv
  · rw [min_eq_left hu, min_eq_left hv]
    exact (min_le_left _ _).trans (ZMod.val_add_le u v)
  · rw [min_eq_left hu, min_eq_right hv]
    rcases le_total (-v).val u.val with h | h
    · have : (u + v).val = u.val - (-v).val := by rw [← ZMod.val_sub h, sub_neg_eq_add]
      exact (min_le_left _ _).trans (by omega)
    · have : (-(u + v)).val = (-v).val - u.val := by
        rw [← ZMod.val_sub h]
        congr 1
        ring
      exact (min_le_right _ _).trans (by omega)
  · rw [min_eq_right hu, min_eq_left hv]
    rcases le_total v.val (-u).val with h | h
    · have : (-(u + v)).val = (-u).val - v.val := by
        rw [← ZMod.val_sub h]
        congr 1
        ring
      exact (min_le_right _ _).trans (by omega)
    · have : (u + v).val = v.val - (-u).val := by
        rw [← ZMod.val_sub h]
        congr 1
        ring
      exact (min_le_left _ _).trans (by omega)
  · rw [min_eq_right hu, min_eq_right hv]
    have : -(u + v) = -u + -v := by ring
    rw [this]
    exact (min_le_right _ _).trans (ZMod.val_add_le _ _)

private theorem noise_cyclic_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  have e : ∀ u w : ZMod l, cyclicDist u w = min (u - w).val (-(u - w)).val := fun u w => by
    rw [cyclicDist, neg_sub]
  rw [e, e, e]
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]
  exact noise_cyc_add _ _

/-- The weights are submultiplicative: `R_xz ≤ R_xy R_yz`. -/
private theorem noise_rho_mul (d : RespData l) (x y z : Site l) :
    1 + d.rho x z ≤ (1 + d.rho x y) * (1 + d.rho y z) := by
  have hdist : torusDist x z ≤ torusDist x y + torusDist y z := by
    simp only [torusDist]
    exact max_le
      ((noise_cyclic_triangle x.1 y.1 z.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((noise_cyclic_triangle x.2 y.2 z.2).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  have h : d.rho x z ≤ d.rho x y + d.rho y z := by
    simp only [RespData.rho]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdist) (Real.sqrt_nonneg _)
  have h1 : 0 ≤ d.rho x y := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ d.rho y z := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [mul_nonneg h1 h2]

/-- `∫_b R_ab^12 D_ab ≤ I_40`, from (5.10). -/
private theorem noise_moment (d : RespData l) (hc : ∀ a, 0 ≤ d.mass a) (hD : ∀ a b, 0 ≤ d.D a b)
    (a : Site l) : ∑ b, d.mass b * (1 + d.rho a b) ^ 12 * d.D a b ≤ d.I 40 := by
  refine le_trans (Finset.sum_le_sum fun b _ => ?_)
    (le_ciSup (Finite.bddAbove_range
      (fun a => ∑ b, d.mass b * (1 + d.rho a b) ^ 40 * d.D a b)) a)
  have h1 : 1 ≤ 1 + d.rho a b := by
    have : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) (hc b)) (hD a b)

/-- `∫_b R_ab^12 D⁽²⁾_ab ≤ K²` when all the moments `∫_b R_ab^12 D_ab` are at most `K`. -/
private theorem noise_conv (d : RespData l) (hc : ∀ a, 0 ≤ d.mass a) (hD : ∀ a b, 0 ≤ d.D a b)
    {K : ℝ} (hK : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ 12 * d.D a b ≤ K) (a : Site l) :
    ∑ b, d.mass b * (1 + d.rho a b) ^ 12 * d.D2 a b ≤ K ^ 2 := by
  have hR : ∀ x y, 0 ≤ 1 + d.rho x y := fun x y => by
    have : 0 ≤ d.rho x y := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hw : ∀ x y, 0 ≤ d.mass y * (1 + d.rho x y) ^ 12 * d.D x y := fun x y =>
    mul_nonneg (mul_nonneg (hc y) (pow_nonneg (hR x y) _)) (hD x y)
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun b _ => hw a b).trans (hK a)
  calc ∑ b, d.mass b * (1 + d.rho a b) ^ 12 * d.D2 a b
      = ∑ x, ∑ b, d.mass b * (1 + d.rho a b) ^ 12 * (d.mass x * d.D a x * d.D x b) := by
        simp only [RespData.D2, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ x, (d.mass x * (1 + d.rho a x) ^ 12 * d.D a x) *
          ∑ b, d.mass b * (1 + d.rho x b) ^ 12 * d.D x b := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have h : (1 + d.rho a b) ^ 12 ≤ (1 + d.rho a x) ^ 12 * (1 + d.rho x b) ^ 12 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (hR a b) (noise_rho_mul d a x b) 12
        have h0 : 0 ≤ d.mass b * d.mass x * d.D a x * d.D x b :=
          mul_nonneg (mul_nonneg (mul_nonneg (hc b) (hc x)) (hD a x)) (hD x b)
        calc d.mass b * (1 + d.rho a b) ^ 12 * (d.mass x * d.D a x * d.D x b)
            = (1 + d.rho a b) ^ 12 * (d.mass b * d.mass x * d.D a x * d.D x b) := by ring
          _ ≤ (1 + d.rho a x) ^ 12 * (1 + d.rho x b) ^ 12 *
                (d.mass b * d.mass x * d.D a x * d.D x b) := mul_le_mul_of_nonneg_right h h0
          _ = _ := by ring
    _ ≤ ∑ x, (d.mass x * (1 + d.rho a x) ^ 12 * d.D a x) * K :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hK x) (hw a x)
    _ = (∑ x, d.mass x * (1 + d.rho a x) ^ 12 * d.D a x) * K := by rw [Finset.sum_mul]
    _ ≤ K * K := mul_le_mul_of_nonneg_right (hK a) hK0
    _ = K ^ 2 := (sq K).symm

/-! ### The entries of the noise matrices -/

/-- `|C_ab|² = 𝔪c_ac_bD_ab`, the definition of `D` in (5.9). -/
private theorem noise_norm_sq (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (a b : Site l) : ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b := by
  have ha := (hmass a).ne'
  have hb := (hmass b).ne'
  have hm0 := hm.ne'
  rw [RespData.D]
  field_simp

private theorem noise_sandwich_apply (C : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ)
    (a b : Site l) : (C * diagonal w * C) a b = ∑ x, C a x * w x * C x b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- The first line of (5.20): `∑_j |N⁰(j)_ab|² = 𝔪c_ac_b D⁽²⁾_ab`. -/
private theorem noise_N0_sum (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (a b : Site l) : ∑ j, ‖d.N0 j a b‖ ^ 2 = d.D2 a b * (d.m * d.mass a * d.mass b) := by
  rw [RespData.D2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : d.N0 j a b = -(d.C a j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) * d.C j b) := by
    rw [RespData.N0, Matrix.neg_apply, noise_sandwich_apply, Finset.sum_eq_single j]
    · simp [RespData.Zdir]
    · intro x _ hx
      simp [RespData.Zdir, hx]
    · simp
  have ha := (hmass a).ne'
  have hb := (hmass b).ne'
  have hj := (hmass j).ne'
  have hm0 := hm.ne'
  rw [e, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, div_pow, one_pow, Real.sq_sqrt (mul_pos hm (hmass j)).le, RespData.D, RespData.D]
  field_simp

/-- The second bound of (5.20): `∑_j |N^ξ(j)_ab|² ≤ 𝔪c_ac_b D⁽²⁾_ab/(1 − q)²`, from the white-noise
bound (5.14) for `ξ`. -/
private theorem noise_Nxi_sum (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) {q : ℝ}
    (hwhite : ∀ f : Site l → ℂ, ∑ j, ‖∑ a, (d.mass a : ℂ) * f a * d.ξ j a‖ ^ 2 ≤
      (∑ a, d.mass a * ‖f a‖ ^ 2) / (d.m * (1 - q) ^ 2)) (a b : Site l) :
    ∑ j, ‖d.Nxi j a b‖ ^ 2 ≤ d.D2 a b / (1 - q) ^ 2 * (d.m * d.mass a * d.mass b) := by
  have e : ∀ j, ‖d.Nxi j a b‖ =
      ‖∑ x, (d.mass x : ℂ) * (d.C a x * d.C x b / (d.mass x : ℂ)) * d.ξ j x‖ := fun j => by
    rw [RespData.Nxi, Matrix.neg_apply, norm_neg, noise_sandwich_apply]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    have hx : (d.mass x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmass x).ne'
    field_simp
  have hsum : ∑ x, d.mass x * ‖d.C a x * d.C x b / (d.mass x : ℂ)‖ ^ 2 =
      d.D2 a b * (d.m ^ 2 * d.mass a * d.mass b) := by
    rw [RespData.D2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have ha := (hmass a).ne'
    have hb := (hmass b).ne'
    have hx := (hmass x).ne'
    have hm0 := hm.ne'
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hmass x), RespData.D,
      RespData.D]
    field_simp
  simp only [e]
  refine (hwhite _).trans_eq ?_
  rw [hsum]
  have hm0 := hm.ne'
  field_simp

/-- A weighted row of a family of matrices whose squared entries sum to at most
`s𝔪c_ac_bD⁽²⁾_ab`. -/
private theorem noise_row_D2 (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (X : Site l → Matrix (Site l) (Site l) ℂ) (s : ℝ) (a : Site l)
    (hX : ∀ b, ∑ j, ‖X j a b‖ ^ 2 ≤ d.D2 a b * s * (d.m * d.mass a * d.mass b)) :
    ∑ j, d.rowW 6 (X j) a ≤ s * ∑ b, d.mass b * (1 + d.rho a b) ^ 12 * d.D2 a b := by
  have e : ∑ j, d.rowW 6 (X j) a =
      (∑ b, (1 + d.rho a b) ^ 12 * ∑ j, ‖X j a b‖ ^ 2) / (d.m * d.mass a) := by
    simp only [RespData.rowW]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [e, div_le_iff₀ (mul_pos hm (hmass a)), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  have hR : 0 ≤ (1 + d.rho a b) ^ 12 := by
    have : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    positivity
  refine (mul_le_mul_of_nonneg_left (hX b) hR).trans_eq ?_
  ring

/-! ### The rows of `N¹` and `C𝒱C` -/

/-- A row of `CMC` for symmetric `C`, `M` with `‖C‖ ≤ 1` is bounded by the norm of `MC_{·a}`. -/
private theorem noise_row_sandwich {C M : Matrix (Site l) (Site l) ℂ} (hC : Cᵀ = C) (hM : Mᵀ = M)
    (hC1 : OpNormLe C 1) (a : Site l) :
    ∑ b, ‖(C * M * C) a b‖ ^ 2 ≤ ∑ b, ‖(M *ᵥ fun x => C x a) b‖ ^ 2 := by
  have hT : (C * M * C)ᵀ = C * M * C := by
    rw [transpose_mul, transpose_mul, hC, hM, Matrix.mul_assoc]
  have e : ∀ b, (C * M * C) a b = (C *ᵥ (M *ᵥ fun x => C x a)) b := fun b => by
    have h : (C * M * C) a b = (C * M * C) b a := by
      have := congrFun (congrFun hT b) a
      rwa [transpose_apply] at this
    rw [h, mulVec_mulVec, Matrix.mul_apply]
    rfl
  simp only [e]
  simpa using hC1 (M *ᵥ fun x => C x a)

/-- The drift matrix `B` of (5.12) is symmetric, hence so is `𝒱`. -/
private theorem noise_Vc_symm (d : RespData l) (hC : d.Cᵀ = d.C) : d.Vcᵀ = d.Vc := by
  have hB : d.Bᵀ = d.B := by
    rw [RespData.B, transpose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [transpose_sub, transpose_mul, diagonal_transpose, hC, Matrix.mul_assoc]
    abel
  rw [RespData.Vc, transpose_add, diagonal_transpose, hB]

/-- `∑_j h_{a,0}(N¹(j))² ≤ J/(𝔪(1 − q)²)`, from `‖C‖ ≤ 1` and (5.14) for `u`. -/
private theorem noise_row_N1 (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hsym : d.Cᵀ = d.C) (hC1 : OpNormLe d.C 1) (hsum : ∀ a, ∑ b, d.mass b * d.D a b = 1)
    {q J : ℝ} (hJ : d.J 0 ≤ J)
    (hu : ∀ a, ∑ j, ‖d.u j a‖ ^ 2 ≤ (∑ b, d.mass b * d.D a b ^ 2) / (d.m * (1 - q) ^ 2))
    (a : Site l) : ∑ j, d.rowW 0 (d.N1 j) a ≤ J / (d.m * (1 - q) ^ 2) := by
  have hD : ∀ a b, 0 ≤ d.D a b := fun a b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hmass a).le) (hmass b).le)
  have huJ : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ J / (d.m * (1 - q) ^ 2) := fun x => by
    refine (hu x).trans (div_le_div_of_nonneg_right ?_ (mul_nonneg hm.le (sq_nonneg _)))
    refine le_trans ?_ hJ
    refine le_ciSup_of_le (Finite.bddAbove_range _) x (le_of_eq ?_)
    simp
  have hCxa : ∀ x, ‖d.C x a‖ ^ 2 = d.m * d.mass a * (d.mass x * d.D a x) := fun x => by
    have h : d.C x a = d.C a x := by
      have := congrFun (congrFun hsym a) x
      rwa [transpose_apply] at this
    rw [h, noise_norm_sq d hm hmass]
    ring
  have hrow : ∀ j, d.rowW 0 (d.N1 j) a ≤ ∑ x, d.mass x * d.D a x * ‖d.u j x‖ ^ 2 := fun j => by
    have h := noise_row_sandwich (M := diagonal (d.u j)) hsym (diagonal_transpose _) hC1 a
    rw [RespData.rowW]
    simp only [mul_zero, pow_zero, one_mul]
    rw [div_le_iff₀ (mul_pos hm (hmass a)), Finset.sum_mul]
    refine h.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
    rw [mulVec_diagonal, norm_mul, mul_pow, hCxa]
    ring
  calc ∑ j, d.rowW 0 (d.N1 j) a
      ≤ ∑ j, ∑ x, d.mass x * d.D a x * ‖d.u j x‖ ^ 2 := Finset.sum_le_sum fun j _ => hrow j
    _ = ∑ x, d.mass x * d.D a x * ∑ j, ‖d.u j x‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ x, d.mass x * d.D a x * (J / (d.m * (1 - q) ^ 2)) :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (huJ x) (mul_nonneg (hmass x).le (hD a x))
    _ = J / (d.m * (1 - q) ^ 2) := by rw [← Finset.sum_mul, hsum a, one_mul]

/-- `h_{a,0}(C𝒱C)² ≤ ‖𝒱‖²`, from `‖C‖ ≤ 1` and `∑_x |C_xa|² = 𝔪c_a`. -/
private theorem noise_row_Vc (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a)
    (hsym : d.Cᵀ = d.C) (hC1 : OpNormLe d.C 1) (hsum : ∀ a, ∑ b, d.mass b * d.D a b = 1)
    {t : ℝ} (hV : OpNormLe d.Vc t) (a : Site l) : d.rowW 0 (d.C * d.Vc * d.C) a ≤ t ^ 2 := by
  have hcol : ∑ x, ‖d.C x a‖ ^ 2 = d.m * d.mass a := by
    have h : ∀ x, ‖d.C x a‖ ^ 2 = d.m * d.mass a * (d.mass x * d.D a x) := fun x => by
      have h : d.C x a = d.C a x := by
        have := congrFun (congrFun hsym a) x
        rwa [transpose_apply] at this
      rw [h, noise_norm_sq d hm hmass]
      ring
    rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.mul_sum, hsum a, mul_one]
  rw [RespData.rowW]
  simp only [mul_zero, pow_zero, one_mul]
  rw [div_le_iff₀ (mul_pos hm (hmass a)), ← hcol]
  exact (noise_row_sandwich hsym (noise_Vc_symm d hsym) hC1 a).trans (hV _)

/-! ### The row estimates -/

/-- (5.20): row estimates for the frozen noise matrices. -/
theorem resp_noiseRows (q J Ac KV KI : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J) (hA : 1 ≤ Ac) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ m₀ : ℝ, ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E : ℝ)
      (d : RespData l), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → m₀ ≤ d.m →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
      RespGuard d q J Ac KV KI 40 →
      (∀ a b, (∑ j, ‖d.N0 j a b‖ ^ 2) / (d.m * d.mass a * d.mass b) = d.D2 a b) ∧
      (∀ a b, (∑ j, ‖d.Nxi j a b‖ ^ 2) / (d.m * d.mass a * d.mass b) ≤ d.D2 a b / (1 - q) ^ 2) ∧
      (∀ a, d.rowW 6 d.C a + ∑ j, (d.rowW 6 (d.N0 j) a + d.rowW 6 (d.Nxi j) a) ≤ Cs) ∧
      ∀ a, (∑ j, d.rowW 0 (d.N1 j) a) + d.rowW 0 (d.C * d.Vc * d.C) a ≤ Cs * J / d.m := by
  obtain ⟨C₁, hC₁, m₁, h₁⟩ := resp_localDrift q J Ac KV KI hq hJ hA
  have h1q : 0 < 1 - q := by linarith [hq.2]
  set K := max KI 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  set s := 1 / (1 - q) ^ 2 with hsdef
  have hs : 0 < s := div_pos one_pos (pow_pos h1q 2)
  have hK2 : 0 ≤ K ^ 2 * (1 + s) := mul_nonneg (sq_nonneg _) (by linarith)
  have hC2 : 0 ≤ C₁ ^ 2 := sq_nonneg _
  refine ⟨K + K ^ 2 * (1 + s) + s + C₁ ^ 2, by linarith, max 1 m₁, ?_⟩
  intro l _ H E d hH hHr hβ hm₀ hν hG hguard
  have hm : 0 < d.m := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hm₀)
  have hm₁ : m₁ ≤ d.m := (le_max_right _ _).trans hm₀
  obtain ⟨-, t₁, t₂, ht₂, ht, hv, hVc⟩ := h₁ l H E d hH hHr hβ hm₁ hν hG hguard
  obtain ⟨hgap, hJ0, -, hI, -, -⟩ := hguard
  obtain ⟨hsym, -, -, hC1, -, hsum, hmass', -⟩ := resp_markov hH hHr d hm hβ hν hG hq hgap
  obtain ⟨hwhite, -, hu, -⟩ := resp_white hH hHr d hm hβ hν hG hq hgap
  have hmass : ∀ a, 0 < d.mass a := fun a => (hmass' a).1
  have hD : ∀ a b, 0 ≤ d.D a b := fun a b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hmass a).le) (hmass b).le)
  have hmom : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ 12 * d.D a b ≤ K := fun a =>
    (noise_moment d (fun a => (hmass a).le) hD a).trans (hI.trans (le_max_left _ _))
  have hN0 := noise_N0_sum d hm hmass
  have hNxi := noise_Nxi_sum d hm hmass hwhite
  refine ⟨fun a b => ?_, fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · rw [hN0, mul_div_cancel_right₀]
    exact (mul_pos (mul_pos hm (hmass a)) (hmass b)).ne'
  · rw [div_le_iff₀ (mul_pos (mul_pos hm (hmass a)) (hmass b))]
    exact hNxi a b
  · have hC : d.rowW 6 d.C a = ∑ b, d.mass b * (1 + d.rho a b) ^ 12 * d.D a b := by
      rw [RespData.rowW, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      have ha := (hmass a).ne'
      have hm0 := hm.ne'
      rw [noise_norm_sq d hm hmass]
      field_simp
    have hconv := noise_conv d (fun a => (hmass a).le) hD hmom a
    have h0 := noise_row_D2 d hm hmass d.N0 1 a fun b => by rw [mul_one, hN0]
    have h1 := noise_row_D2 d hm hmass d.Nxi s a fun b => by
      rw [hsdef, mul_one_div]
      exact hNxi a b
    have h0' := h0.trans (mul_le_mul_of_nonneg_left hconv zero_le_one)
    have h1' := h1.trans (mul_le_mul_of_nonneg_left hconv hs.le)
    have hCK : d.rowW 6 d.C a ≤ K := hC.trans_le (hmom a)
    rw [Finset.sum_add_distrib]
    linarith
  · have h1 := noise_row_N1 d hm hmass hsym hC1 hsum hJ0 hu a
    have h2 := noise_row_Vc d hm hmass hsym hC1 hsum hVc a
    have ht₁ : 0 ≤ t₁ := (norm_nonneg _).trans (hv a)
    have hJm : 0 ≤ J / d.m := div_nonneg (by linarith) hm.le
    have htC : t₂ ≤ C₁ * Real.sqrt (J / d.m) := by linarith
    have h3 : t₂ ^ 2 ≤ C₁ ^ 2 * (J / d.m) := by
      refine (pow_le_pow_left₀ ht₂ htC 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt hJm]
    have h4 : J / (d.m * (1 - q) ^ 2) = s * (J / d.m) := by
      rw [hsdef, div_mul_div_comm, one_mul, mul_comm d.m]
    have h5 : (s + C₁ ^ 2) * (J / d.m) ≤ (K + K ^ 2 * (1 + s) + s + C₁ ^ 2) * (J / d.m) :=
      mul_le_mul_of_nonneg_right (by linarith) hJm
    rw [mul_div_assoc]
    linarith

/-- (5.21): the tested noise row, with `Φ̄` and with `Φ`. -/
theorem resp_noiseTest {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E q J Ac : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hq : 0 ≤ q ∧ q < 1) (hgap : AnalyticGap (analyticQ d.G d.β) q) (hJ : d.J 0 ≤ J)
    (hA : ∀ x, wNorm 4 d.mass (d.C *ᵥ x) ≤ Ac ^ 2 * wNorm (4 / 3) d.mass x)
    (f : Site l → ℂ) (a : Site l) :
    ∑ j, ‖∑ b, (d.mass b : ℂ) * f b * star (d.Phi a b) * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2 ≤
      Real.sqrt J * Ac ^ 2 / (d.m * (1 - q) ^ 2) * ∑ b, d.P a b * ‖f b‖ ^ 2 ∧
    ∑ j, ‖∑ b, (d.mass b : ℂ) * f b * d.Phi a b * d.Nxi j a b /
        ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2 ≤
      Real.sqrt J * Ac ^ 2 / (d.m * (1 - q) ^ 2) * ∑ b, d.P a b * ‖f b‖ ^ 2 := by
  obtain ⟨-, -, -, -, -, -, hmass', -⟩ := resp_markov hH hHr d hm hβ hν hG hq hgap
  obtain ⟨hwhite, -⟩ := resp_white hH hHr d hm hβ hν hG hq hgap
  have hmass : ∀ a, 0 < d.mass a := fun a => (hmass' a).1
  have hsm := (resp_smoothing hH hHr d hm hβ hν hG hJ (abs_nonneg Ac)
    (by simpa only [sq_abs] using hA) d.C (Or.inl rfl)).2 a
  simp only [sq_abs] at hsm
  have hm0 := hm.ne'
  have ha := (hmass a).ne'
  -- the bound for a test with `|w_b| = |f_b C_ab|/(𝔪c_a)`
  have key : ∀ w : Site l → ℂ, (∀ b, ‖w b‖ = ‖f b‖ * ‖d.C a b‖ / (d.m * d.mass a)) →
      ∑ j, ‖∑ b, w b * d.Nxi j a b‖ ^ 2 ≤
        Real.sqrt J * Ac ^ 2 / (d.m * (1 - q) ^ 2) * ∑ b, d.P a b * ‖f b‖ ^ 2 := fun w hw => by
    set g : Site l → ℂ := fun x => d.C a x * (d.C *ᵥ w) x / (d.mass x : ℂ) with hg
    have e : ∀ j, ‖∑ b, w b * d.Nxi j a b‖ = ‖∑ x, (d.mass x : ℂ) * g x * d.ξ j x‖ := fun j => by
      have h : ∑ b, w b * d.Nxi j a b = -∑ x, (d.mass x : ℂ) * g x * d.ξ j x := by
        have h1 : ∀ x, (d.mass x : ℂ) * g x * d.ξ j x =
            ∑ b, d.C a x * d.ξ j x * (d.C x b * w b) := fun x => by
          have hx : (d.mass x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmass x).ne'
          rw [← Finset.mul_sum, hg]
          simp only [mulVec, dotProduct]
          field_simp
        simp only [h1, RespData.Nxi, Matrix.neg_apply, noise_sandwich_apply, mul_neg,
          Finset.sum_neg_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_)
        ring
      rw [h, norm_neg]
    have hgsum : ∑ x, d.mass x * ‖g x‖ ^ 2 =
        d.m * d.mass a * ∑ x, d.D a x * ‖(d.C *ᵥ w) x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx := (hmass x).ne'
      rw [hg]
      simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hmass x)]
      rw [RespData.D]
      field_simp
    have hwsum : ∑ b, ‖w b‖ ^ 2 = (∑ b, d.P a b * ‖f b‖ ^ 2) / (d.m * d.mass a) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb := (hmass b).ne'
      rw [hw, RespData.P, div_pow, mul_pow, noise_norm_sq d hm hmass]
      field_simp
    simp only [e]
    refine (hwhite g).trans ?_
    have hb := mul_le_mul_of_nonneg_left (hsm w) (mul_pos hm (hmass a)).le
    rw [hgsum]
    refine (div_le_div_of_nonneg_right hb (mul_nonneg hm.le (sq_nonneg _))).trans_eq ?_
    rw [hwsum]
    field_simp
  have hs : ∀ b, ‖((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ =
      Real.sqrt (d.m * d.mass a * d.mass b) := fun b => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  -- both conjugations of `Φ` have the same modulus
  have hw : ∀ (z : Site l → ℂ), (∀ b, ‖z b‖ = ‖d.Phi a b‖) →
      ∑ j, ‖∑ b, (d.mass b : ℂ) * f b * z b * d.Nxi j a b /
          ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)‖ ^ 2 ≤
        Real.sqrt J * Ac ^ 2 / (d.m * (1 - q) ^ 2) * ∑ b, d.P a b * ‖f b‖ ^ 2 := fun z hz => by
    have h := key (fun b => (d.mass b : ℂ) * f b * z b /
      ((Real.sqrt (d.m * d.mass a * d.mass b) : ℝ) : ℂ)) fun b => by
        have hb := (hmass b).ne'
        have hpos : 0 < d.m * d.mass a * d.mass b := mul_pos (mul_pos hm (hmass a)) (hmass b)
        rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hmass b), hz, RespData.Phi, norm_div, hs]
        have h2 : d.mass b * ‖f b‖ * (‖d.C a b‖ / Real.sqrt (d.m * d.mass a * d.mass b)) /
              Real.sqrt (d.m * d.mass a * d.mass b) =
            d.mass b * ‖f b‖ * ‖d.C a b‖ / Real.sqrt (d.m * d.mass a * d.mass b) ^ 2 := by
          ring
        rw [h2, Real.sq_sqrt hpos.le]
        field_simp
    simpa only [div_mul_eq_mul_div] using h
  exact ⟨hw (fun b => star (d.Phi a b)) fun b => norm_star _, hw (d.Phi a) fun _ => rfl⟩

end Anderson2D.Flow
