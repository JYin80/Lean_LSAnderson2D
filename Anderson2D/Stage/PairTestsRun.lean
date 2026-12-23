module

public import Anderson2D.Stage.PairTestsStart
public import Anderson2D.Stage.FixedShiftLine

/-!
# The pair tests along a window of one stage

The matrix `D_sC_sD_s` of §14.9 in frozen coordinates along the run of a stage: it is linear in the
resolvent, `D_sC_sD_s = R_uG_sR_u`, so its increment over a window is the drift sum of
(14.19) [wa:bounds], a grid martingale whose bracket is the integral of the rate of two fixed lists,
and a remainder with small entries. At a first contact with (14.18) [wa:pair] the lists that detect
the grid martingale under a small bracket have a lower bound for their prior weight.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### Frozen coordinates -/

section Frozen

variable {l : ℕ} [NeZero l] {d₀ d : RespData l}

/-- The diagonal matrix `R = diag √(βy)` of a state, §14.3. -/
def pair_R (d : RespData l) : Matrix (Site l) (Site l) ℂ := diagonal fun x => (fixed_r d x : ℂ)

/-- `D_sR_s = R_u` for `D_s = R_uR_s^{−1}`. -/
theorem pair_ratio_R (h : RootState d) (d₀ : RespData l) :
    ratioDiag d₀ d * pair_R d = pair_R d₀ ∧ pair_R d * ratioDiag d₀ d = pair_R d₀ := by
  have e : ∀ x, (((Real.sqrt (d₀.β * d₀.y x) / Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) *
      (fixed_r d x : ℂ) = (fixed_r d₀ x : ℂ) := fun x => by
    have := (fixed_r_pos h.1 (fixed_y_pos h) x).ne'
    rw [← Complex.ofReal_mul]
    congr 1
    change Real.sqrt (d₀.β * d₀.y x) / fixed_r d x * fixed_r d x = Real.sqrt (d₀.β * d₀.y x)
    rw [div_mul_cancel₀ _ this]
  constructor
  · rw [ratioDiag, pair_R, pair_R, diagonal_mul_diagonal]
    exact congrArg diagonal (funext e)
  · rw [ratioDiag, pair_R, pair_R, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun x => by rw [mul_comm]; exact e x)

/-- §14.9, frozen coordinates: `D_sC_sD_s = R_uG_sR_u` is linear in the resolvent. -/
theorem pair_frozen (h : RootState d) (d₀ : RespData l) :
    ratioDiag d₀ d * d.C * ratioDiag d₀ d = pair_R d₀ * fixed_G d 0 * pair_R d₀ := by
  obtain ⟨e1, e2⟩ := pair_ratio_R h d₀
  rw [fixed_G_zero h, fixed_C_eq h.1]
  change ratioDiag d₀ d * (pair_R d * d.G * pair_R d) * ratioDiag d₀ d = _
  calc _ = (ratioDiag d₀ d * pair_R d) * d.G * (pair_R d * ratioDiag d₀ d) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [e1, e2]

/-- §14.9: the drift `D_sC𝒱CD_s` is `R_uG_sV_sG_sR_u` with `V_s = R_s𝒱_sR_s`. -/
theorem pair_frozen_drift (h : RootState d) (d₀ : RespData l) :
    pair_R d₀ * (fixed_G d 0 * fixed_V d 0 * fixed_G d 0) * pair_R d₀ = pair_dr d₀ d := by
  obtain ⟨e1, e2⟩ := pair_ratio_R h d₀
  rw [pair_dr, fixed_V_zero h, fixed_G_zero h, fixed_C_eq h.1]
  change _ * (_ * (pair_R d * d.Vc * pair_R d) * _) * _ = ratioDiag d₀ d *
    (pair_R d * d.G * pair_R d * d.Vc * (pair_R d * d.G * pair_R d)) * ratioDiag d₀ d
  calc _ = (ratioDiag d₀ d * pair_R d) * d.G * pair_R d * d.Vc * pair_R d * d.G *
        (pair_R d * ratioDiag d₀ d) := by rw [e1, e2]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The coefficient `p_j` of the scaled pencil is `βyξ(j)` for the field noise `ξ = 𝒮Z`. -/
theorem pair_p_eq (h : RootState d) (hdet : IsUnit (1 - d.Qd).det) (j x : Site l) :
    fixed_p d j x = (fixed_r d x : ℂ) * d.ξ j x * (fixed_r d x : ℂ) := by
  have hβ := h.1
  have hy := fixed_y_pos h x
  have hSQ : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
  have hξ : d.ξ j x = d.Zdir j x - d.u j x := by
    have e : d.ξ j = d.Zdir j - d.u j := by
      have hZ : d.Zdir j = (1 - d.Qd) *ᵥ d.Zdir j + d.Qd *ᵥ d.Zdir j := by
        rw [sub_mulVec, one_mulVec, sub_add_cancel]
      simp only [RespData.ξ, RespData.u]
      conv_lhs => rw [hZ]
      rw [mulVec_add, mulVec_mulVec, hSQ, one_mulVec, mulVec_mulVec, sub_neg_eq_add]
    rw [e]; rfl
  have hr2 : (fixed_r d x : ℂ) * (fixed_r d x : ℂ) = ((d.β * d.y x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, fixed_r, Real.mul_self_sqrt (mul_pos hβ hy).le]
  have hZ : ((d.β * d.y x : ℝ) : ℂ) * d.Zdir j x =
      if x = j then ((Real.sqrt d.β : ℝ) : ℂ) else 0 := by
    by_cases hx : x = j
    · subst hx
      simp only [RespData.Zdir, ite_true]
      rw [← Complex.ofReal_mul]
      congr 1
      have e : d.m * d.mass x = d.β * d.y x ^ 2 := by
        rw [RespData.mass, RespData.h]
        have := h.2.1.ne'
        field_simp
      rw [e, Real.sqrt_mul hβ.le, Real.sqrt_sq hy.le]
      have := hy.ne'
      have h2 := (Real.sqrt_pos.2 hβ).ne'
      field_simp
      exact (Real.sq_sqrt hβ.le).symm
    · simp [RespData.Zdir, hx]
  rw [fixed_p, hξ, ← hZ]
  linear_combination (-(d.Zdir j x) + d.u j x) * hr2

/-- §14.9: the noise of `R_uG_sR_u` in the direction `j` is `−D_sN(j)D_s`, `N(j) = −C[ξ(j)]C`. -/
theorem pair_frozen_noise (h : RootState d) (hdet : IsUnit (1 - d.Qd).det) (d₀ : RespData l)
    (j : Site l) :
    pair_R d₀ * (fixed_G d 0 * diagonal (fixed_p d j) * fixed_G d 0) * pair_R d₀ =
      -(ratioDiag d₀ d * d.Nxi j * ratioDiag d₀ d) := by
  obtain ⟨e1, e2⟩ := pair_ratio_R h d₀
  have e3 : diagonal (fixed_p d j) = pair_R d * diagonal (d.ξ j) * pair_R d := by
    rw [pair_R, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun x => pair_p_eq h hdet j x)
  have hC : d.C = pair_R d * d.G * pair_R d := fixed_C_eq h.1
  rw [e3, fixed_G_zero h, RespData.Nxi, hC]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  calc _ = (ratioDiag d₀ d * pair_R d) * d.G * pair_R d * diagonal (d.ξ j) * pair_R d * d.G *
        (pair_R d * ratioDiag d₀ d) := by rw [e1, e2]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `R_uR_u^{−1} = 1`: at the window start `R_uG_uR_u = C_u`. -/
theorem pair_frozen_start (h : RootState d₀) : pair_R d₀ * fixed_G d₀ 0 * pair_R d₀ = d₀.C := by
  rw [fixed_G_zero h, fixed_C_eq h.1]; rfl

end Frozen

/-! ### The bilinear form on two lists -/

section Lists

variable {l : ℕ} [NeZero l] {N m : ℕ} {c : Site l → ℝ}

/-- The form of two lists is additive in the matrix. -/
theorem pair_val_add (c : Site l → ℝ) (X Y : Matrix (Site l) (Site l) ℂ)
    (w : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N)) :
    pair_val c (X + Y) w = pair_val c X w + pair_val c Y w := by
  rw [pair_val, add_mulVec, dotProduct_add]; rfl

/-- The form of two lists is homogeneous in the matrix. -/
theorem pair_val_smul (c : Site l → ℝ) (q : ℂ) (X : Matrix (Site l) (Site l) ℂ)
    (w : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N)) :
    pair_val c (q • X) w = q * pair_val c X w := by
  rw [pair_val, smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl

/-- The form of two lists over a finite sum of matrices. -/
theorem pair_val_sum {ι : Type*} (c : Site l → ℝ) (s : Finset ι)
    (X : ι → Matrix (Site l) (Site l) ℂ)
    (w : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N)) :
    pair_val c (∑ i ∈ s, X i) w = ∑ i ∈ s, pair_val c (X i) w := by
  rw [pair_val, Matrix.sum_mulVec, dotProduct_sum]; rfl

/-- The size `(8(1 + N)²4^N)²` of the form of two lists with bins at most `N` on a matrix with
entries at most one. -/
def pair_vb (N : ℕ) : ℝ := (8 * (1 + N : ℝ) ^ 2 * 4 ^ N) ^ 2

/-- `pair_vb ≥ 1`. -/
theorem pair_one_le_vb (N : ℕ) : 1 ≤ pair_vb N := by
  unfold pair_vb
  have h1 : (1 : ℝ) ≤ (1 + N : ℝ) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have h2 : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) h2)

/-- The `ℓ¹` norm of one draw: at most `8(1 + N)²4^N` when every mass is at least `2^{−4N/3}`. -/
private theorem pr_out_le (hN : ∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ c z) (a : Pair_Label l N) :
    ∑ z, ‖pair_out c a z‖ ≤ 8 * (1 + N : ℝ) ^ 2 * 4 ^ N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rcases a with _ | ⟨z, j, e⟩
  · simp only [pair_out, Pi.zero_apply, norm_zero, Finset.sum_const_zero]; positivity
  · have e1 : ∑ x, ‖pair_out c (some (z, j, e)) x‖ =
        ‖(pair_q j : ℂ) * pair_phase e / ((Real.sqrt (c z) : ℝ) : ℂ)‖ := by
      rw [Finset.sum_eq_single z]
      · simp [pair_out]
      · intro x _ hx
        simp [pair_out, Pi.single_eq_of_ne hx]
      · intro h; exact absurd (Finset.mem_univ z) h
    have hp : ‖pair_phase e‖ = 2 := by fin_cases e <;> simp [pair_phase]
    have hj := Finset.mem_Icc.1 j.property
    have hj' : |((j : ℤ) : ℝ)| ≤ N := by
      rw [abs_le]; exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    have hq : pair_q j ≤ 4 * (1 + N : ℝ) ^ 2 * (2 : ℝ) ^ ((N : ℝ) / 3) := by
      unfold pair_q
      have h1 := abs_nonneg ((j : ℤ) : ℝ)
      refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
        (by linarith) 2) (by norm_num)) ?_ (by positivity) (by positivity)
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have := (abs_le.1 hj').1
      linarith
    have hs : (2 : ℝ) ^ (-(2 / 3 * N : ℝ)) ≤ Real.sqrt (c z) := by
      refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) (hN z))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have hs0 : (0 : ℝ) < (2 : ℝ) ^ (-(2 / 3 * N : ℝ)) := by positivity
    rw [e1, norm_div, norm_mul, hp, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (pair_q_pos _).le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (hs0.trans_le hs)]
    have h4 : (4 : ℝ) ^ N = (2 : ℝ) ^ ((N : ℝ) / 3) * (2 : ℝ) ^ (5 / 3 * N : ℝ) := by
      rw [← Real.rpow_add (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h5 : 1 ≤ (2 : ℝ) ^ (5 / 3 * N : ℝ) * Real.sqrt (c z) := by
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (5 / 3 * N : ℝ) * (2 : ℝ) ^ (-(2 / 3 * N : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]
            exact Real.one_le_rpow (by norm_num) (by linarith)
        _ ≤ _ := by gcongr
    calc pair_q j * 2 ≤ 4 * (1 + N : ℝ) ^ 2 * (2 : ℝ) ^ ((N : ℝ) / 3) * 2 := by gcongr
      _ = 8 * (1 + N : ℝ) ^ 2 * (2 : ℝ) ^ ((N : ℝ) / 3) * 1 := by ring
      _ ≤ 8 * (1 + N : ℝ) ^ 2 * (2 : ℝ) ^ ((N : ℝ) / 3) *
          ((2 : ℝ) ^ (5 / 3 * N : ℝ) * Real.sqrt (c z)) := by gcongr
      _ = _ := by rw [h4]; ring

/-- The `ℓ¹` norm of the average of a list. -/
private theorem pr_mean_le (hN : ∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ c z)
    (w : Fin m → Pair_Label l N) :
    ∑ z, ‖pair_mean c w z‖ ≤ 8 * (1 + N : ℝ) ^ 2 * 4 ^ N := by
  set B := 8 * (1 + N : ℝ) ^ 2 * 4 ^ N with hB
  have hB0 : 0 ≤ B := by positivity
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simpa [pair_mean] using hB0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  calc ∑ z, ‖pair_mean c w z‖ ≤ ∑ z, (m : ℝ)⁻¹ * ∑ i, ‖pair_out c (w i) z‖ := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [pair_mean, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_natCast,
          Finset.sum_apply]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (m : ℝ)⁻¹ * ∑ i, ∑ z, ‖pair_out c (w i) z‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, B := by
        gcongr with i _
        exact pr_out_le hN (w i)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- A matrix with entries at most `ε` has a form at most `ε(8(1 + N)²4^N)²` on two lists. -/
theorem pair_val_entry (hN : ∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ c z)
    {X : Matrix (Site l) (Site l) ℂ} {ε : ℝ} (hX : ∀ a b, ‖X a b‖ ≤ ε)
    (w : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N)) :
    ‖pair_val c X w‖ ≤ ε * pair_vb N := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hX 0 0)
  have h1 := pr_mean_le hN w.1
  have h2 := pr_mean_le hN w.2
  set B := 8 * (1 + N : ℝ) ^ 2 * 4 ^ N with hB
  have hB0 : 0 ≤ B := by positivity
  have h3 : ∀ a, ‖(X *ᵥ pair_mean c w.1) a‖ ≤ ε * B := fun a => by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖X a b * pair_mean c w.1 b‖ ≤ ∑ b, ε * ‖pair_mean c w.1 b‖ :=
          Finset.sum_le_sum fun b _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hX a b) (norm_nonneg _)
      _ ≤ ε * B := by rw [← Finset.mul_sum]; gcongr
  calc ‖pair_val c X w‖ ≤ ∑ a, ‖pair_mean c w.2 a * (X *ᵥ pair_mean c w.1) a‖ := norm_sum_le _ _
    _ ≤ ∑ a, ‖pair_mean c w.2 a‖ * (ε * B) := Finset.sum_le_sum fun a _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h3 a) (norm_nonneg _)
    _ ≤ B * (ε * B) := by rw [← Finset.sum_mul]; gcongr
    _ = _ := by rw [pair_vb]; ring

end Lists

/-! ### The grid martingale of a window -/

section Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

section Defs

variable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
  (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
  (ω : GridSpace (Site l) n Ωs) (r : ℕ)

/-- The derivative `∂_yG` of the resolvent at the node `i` of the stage `r` in the potential. -/
def pair_dG (i : ℕ) (y : Site l) : Matrix (Site l) (Site l) ℂ :=
  of fun a b => fderiv ℝ (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fixed_X 0) i Z a b)
    (gridX g (1 / 𝔪) i ω) (Pi.single y 1)

/-- The coefficient of the scalar test of §14.9 on two lists, for the window that starts at the
node `i₀`: `Z·ȳᵀR_u(∂_yG)R_ux̄` in the frozen mass `c⁰`. -/
def pair_coef {N q : ℕ} (i₀ : ℕ) (Z : ℝ)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) (i : ℕ) (y : Site l) : ℂ :=
  let d₀ := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀
  pair_val d₀.mass ((Z : ℂ) • (pair_R d₀ * pair_dG E 𝔪 𝔟 ρ m g ℰ k ω r i y * pair_R d₀)) w

/-- The scalar grid martingale of two lists on the nodes `i₀ ≤ i < i₂`. -/
def pair_mart {N q : ℕ} (i₀ i₂ : ℕ) (Z : ℝ)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) : ℂ :=
  ∑ i ∈ Finset.Ico i₀ i₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) *
    ∑ y, ((drawAt ω i y : ℝ) : ℂ) * pair_coef E 𝔪 𝔟 ρ m g ℰ k ω r i₀ Z w i y

/-- The bracket of the scalar grid martingale of two lists on the nodes `i₀ ≤ i < i₂`. -/
def pair_brk {N q : ℕ} (i₀ i₂ : ℕ) (Z : ℝ)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) : ℝ :=
  ∑ i ∈ Finset.Ico i₀ i₂, g.stepVarN (1 / 𝔪) i *
    ∑ y, ‖pair_coef E 𝔪 𝔟 ρ m g ℰ k ω r i₀ Z w i y‖ ^ 2

/-- The state at the `q`-th node of a window that starts at the node `i₀`. -/
abbrev pair_ds (i₀ q : ℕ) : RespData l := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i₀ + q)

/-- The matrix of (14.19) [wa:bounds] over the window from the node `i₀` to the node `i₂`:
`D_sC_sD_s − C_u − ΣΔ_iD_iC_i𝒱_iC_iD_i`. -/
def pair_M (i₀ i₂ : ℕ) : Matrix (Site l) (Site l) ℂ :=
  let ds := pair_ds E 𝔪 𝔟 ρ m g ℰ k ω r i₀
  ratioDiag (ds 0) (ds (i₂ - i₀)) * (ds (i₂ - i₀)).C * ratioDiag (ds 0) (ds (i₂ - i₀)) -
    (ds 0).C - ∑ q ∈ Finset.range (i₂ - i₀),
      ((gridTime g (i₀ + (q + 1)) - gridTime g (i₀ + q) : ℝ) : ℂ) • pair_dr (ds 0) (ds q)

/-- The hypotheses on the path for a window of the stage `r` from the node `i₀` to the node `i₂`,
which may be the state before the next join: sizes at most `V`, good nodes before `i₂`, bounded
draws, small remainders `ϖ` per unit time and second-order sums at most `tolχ`. -/
structure Pair_Run (V ϖ tolχ : ℝ) (i₀ i₂ : ℕ) : Prop where
  /-- The corrections are symmetric. -/
  sym : ∀ j ω, (ℰ j ω).IsSymm
  /-- The joins increase. -/
  mono : StrictMono k
  /-- `𝔪 ≥ 1`. -/
  h𝔪 : 1 ≤ 𝔪
  /-- `Y > 0`. -/
  hY : 0 < m.im
  /-- `𝔟 > 1`. -/
  h𝔟 : 1 < 𝔟
  /-- The window starts in the stage `r`. -/
  start : k r ≤ i₀
  /-- The window is not empty. -/
  lt : i₀ < i₂
  /-- The window ends at the next join at the latest. -/
  stop : i₂ ≤ k (r + 1)
  /-- The nodes are nodes of the grid. -/
  le_n : i₂ ≤ n
  /-- `Y ≥ V^{−1}`. -/
  V_Y : V⁻¹ ≤ m.im
  /-- `Y ≤ V`. -/
  Y_V : m.im ≤ V
  /-- The number of sites. -/
  l_V : (l : ℝ) ^ 2 ≤ V
  /-- The remaining variance. -/
  β_V : ∀ i < i₂, (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V
  /-- The free root. -/
  m_V : ‖m‖ + m.im + 2 / m.im ≤ V
  /-- The radius of the continuation. -/
  ρ_pos : 0 < ρ
  /-- The radius is small. -/
  ρ_le : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)
  /-- The root exists before `i₂`. -/
  some : ∀ i, k r ≤ i → i < i₂ → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome
  /-- The nodes before `i₂` are good. -/
  good : ∀ i, k r ≤ i → i < i₂ → fixed_Good m (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i)
  /-- Good draws make small steps. -/
  stp : ∀ i, i₀ ≤ i → i < i₂ → fixed_Stp 𝔪 ρ V ϖ g ω i
  /-- The draws are bounded and the second-order sums of the resolvent are small. -/
  tests : StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) []
    [fixed_X 0] 1 tolχ ω r

end Defs

variable {E 𝔪 𝔟 ρ V ϖ tolχ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {r i₀ i₂ : ℕ}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The scale `K = 𝔪/Y` and the width `β = Y²e^{−s}/𝔪` along the run. -/
theorem pair_ds_size (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i : ℕ) :
    (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).m = 1 / (1 / 𝔪 * m.im) ∧
      (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).β = m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) :=
  ⟨rfl, rfl⟩

/-- The node facts of a window: the draws, the stop after the window, and the roots up to `i₂`. -/
theorem Pair_Run.pair_nodes (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) :
    i₂ ≤ k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r ∧
      (∀ i, i₀ ≤ i → i < i₂ → ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) ∧
      ∀ i, i₀ ≤ i → i ≤ i₂ → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome ∧
        RootState (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) := by
  have h1 := h.start
  have h2 := h.lt
  have h3 := h.stop
  have h4 := h.le_n
  have hst : i₂ ≤ k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r := by
    have := fixed_before (i₂ := i₂ - 1) h.sym h.mono (by omega) (by omega)
      (fun i hi hi' => h.some i hi (by omega)) (fun i hi hi' => h.good i hi (by omega))
    omega
  have hdr : ∀ i, i₀ ≤ i → i < i₂ → ∀ y,
      |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) :=
    fun i hi hi' => h.tests.1 i (by omega) (by omega) (by omega)
  have h𝔪 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hsome : ∀ i, i₀ ≤ i → i ≤ i₂ → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome := by
    intro i hi hi'
    rcases hi'.lt_or_eq with hlt | heq
    · exact h.some i (by omega) hlt
    · subst heq
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h5 := fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.2 l
        (Ωs := Ωs) E 𝔪 𝔟 ρ V m g ℰ k ω r j h.sym h.mono h𝔪 h.hY h.h𝔟 (by omega) (by omega)
        h.V_Y h.Y_V h.l_V (h.β_V j (by omega)) h.m_V h.ρ_pos h.ρ_le (h.some j (by omega) (by omega))
        (h.good j (by omega) (by omega))
      exact (h5.2.2 (by omega) (h.stp j (by omega) (by omega)
        (hdr j (by omega) (by omega))).1).1
  exact ⟨hst, hdr, fun i hi hi' => ⟨hsome i hi hi', smoothWindow_rootState E 𝔪 𝔟 ρ m g ℰ k ω h.sym
    h.mono h𝔪 h.hY h.h𝔟 r i (by omega) (by omega) (hsome i hi hi')⟩⟩

/-- §14.9, the increment of `D_sC_sD_s` over a window: the matrix of (14.19) [wa:bounds] is
`R_u(Σ_i√v_iΣ_yw_{i,y}∂_yG_i + E)R_u` with the entries of `E` at most `tolχ + ϖ(s − u)`. -/
theorem Pair_Run.pair_tele (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) :
    ∃ Er : Matrix (Site l) (Site l) ℂ,
      (∀ a b, ‖Er a b‖ ≤ tolχ + ϖ * (gridTime g i₂ - gridTime g i₀)) ∧
      pair_M E 𝔪 𝔟 ρ m g ℰ k ω r i₀ i₂ = pair_R (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀) *
        ((∑ i ∈ Finset.Ico i₀ i₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • pair_dG E 𝔪 𝔟 ρ m g ℰ k ω r i y) + Er) *
        pair_R (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀) := by
  obtain ⟨hst, hdr, hnd⟩ := h.pair_nodes
  have h1 := h.start
  have h2 := h.lt
  have h3 := h.stop
  have h4 := h.le_n
  have h𝔪 : 0 < 𝔪 := by linarith [h.h𝔪]
  set d : ℕ → RespData l := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r with hdd
  set F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fixed_X 0) with hF
  set Δ : ℕ → ℝ := fun i => gridTime g (i + 1) - gridTime g i with hΔd
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ h.sym j ω
  have hobs : stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r = stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r := by
    rw [stageObsFn_eq_E, hcE]
  obtain ⟨-, -, hchaos⟩ := h.tests
  set w' : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ) with hw'
  set P : ℕ → Matrix (Site l) (Site l) ℂ := fun i => ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
    ∑ y, w' i y • pair_dG E 𝔪 𝔟 ρ m g ℰ k ω r i y with hP
  set X : ℕ → Site l → Site l → ℂ := fun i a b => ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
    (w' i ⬝ᵥ (stageHess (F i) (gridX g (1 / 𝔪) i ω) a b *ᵥ w' i) -
      (stageHess (F i) (gridX g (1 / 𝔪) i ω) a b).trace) with hX
  have hone : ∀ i ∈ Finset.Ico i₀ i₂, ∀ a b, ‖fixed_G (d (i + 1)) 0 a b -
      fixed_G (d i) 0 a b -
      (Δ i : ℂ) * (fixed_G (d i) 0 * fixed_V (d i) 0 * fixed_G (d i) 0) a b -
      P i a b - X i a b‖ ≤ ϖ * Δ i := by
    intro i hi a b
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have h5 := fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.2 l
      (Ωs := Ωs) E 𝔪 𝔟 ρ V m g ℰ k ω r i h.sym h.mono h𝔪 h.hY h.h𝔟 (by omega) (by omega)
      h.V_Y h.Y_V h.l_V (h.β_V i hi2) h.m_V h.ρ_pos h.ρ_le (h.some i (by omega) hi2)
      (h.good i (by omega) hi2)
    have h6 := h.stp i hi1 hi2 (hdr i hi1 hi2)
    exact (((h5.2.2 (by omega) h6.1).2.2 0 le_rfl a b).2).trans h6.2
  set S := ∑ i ∈ Finset.Ico i₀ i₂, (Δ i : ℂ) •
    (fixed_G (d i) 0 * fixed_V (d i) 0 * fixed_G (d i) 0) with hS
  set M := ∑ i ∈ Finset.Ico i₀ i₂, P i with hM
  refine ⟨fixed_G (d i₂) 0 - fixed_G (d i₀) 0 - S - M, fun a b => ?_, ?_⟩
  · have e1 : (fixed_G (d i₂) 0 - fixed_G (d i₀) 0 - S - M) a b =
        (∑ i ∈ Finset.Ico i₀ i₂, X i a b) +
        ∑ i ∈ Finset.Ico i₀ i₂, (fixed_G (d (i + 1)) 0 a b - fixed_G (d i) 0 a b -
          (Δ i : ℂ) * (fixed_G (d i) 0 * fixed_V (d i) 0 * fixed_G (d i) 0) a b -
          P i a b - X i a b) := by
      simp only [hM, hS, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib]
      have := Finset.sum_Ico_sub (fun i => fixed_G (d i) 0 a b) h2.le
      rw [Finset.sum_sub_distrib] at this
      linear_combination -this
    have h5 := hchaos (fixed_X 0) (List.mem_singleton.2 rfl) i₀ i₂ h1 h2.le hst a b
    rw [hobs] at h5
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add h5 ?_)
    refine (norm_sum_le_of_le _ fun i hi => hone i hi a b).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_Ico_sub _ h2.le]
  · have hR := fun i hi hi' => (hnd i hi hi').2
    have e2 : i₀ + (i₂ - i₀) = i₂ := by omega
    have e3 : ∑ q ∈ Finset.range (i₂ - i₀),
        ((gridTime g (i₀ + (q + 1)) - gridTime g (i₀ + q) : ℝ) : ℂ) • pair_dr (d i₀) (d (i₀ + q)) =
        pair_R (d i₀) * S * pair_R (d i₀) := by
      rw [hS, Finset.sum_Ico_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      have := Finset.mem_range.1 hq
      rw [Matrix.mul_smul, Matrix.smul_mul, pair_frozen_drift (hR (i₀ + q) (by omega) (by omega))]
      rfl
    unfold pair_M pair_ds
    simp only [e2, add_zero]
    rw [e3, pair_frozen (hR i₂ h2.le le_rfl), ← pair_frozen_start (hR i₀ le_rfl h2.le)]
    noncomm_ring

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The scalar martingale of two lists is the form of the matrix martingale on the lists. -/
theorem pair_mart_eq {N q : ℕ} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i₀ i₂ : ℕ) (Z : ℝ)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) :
    pair_mart E 𝔪 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w =
      pair_val (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀).mass ((Z : ℂ) •
        (pair_R (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀) *
          (∑ i ∈ Finset.Ico i₀ i₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
            ∑ y, ((drawAt ω i y : ℝ) : ℂ) • pair_dG E 𝔪 𝔟 ρ m g ℰ k ω r i y) *
          pair_R (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀))) w := by
  rw [Matrix.mul_sum, Matrix.sum_mul, pair_val_smul, pair_val_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, pair_val_smul, Matrix.mul_sum, Matrix.sum_mul,
    pair_val_sum, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, pair_val_smul, pair_coef]
  simp only [pair_val_smul]
  ring

/-- §14.9: on two lists the form of `Z𝓜` and the scalar grid martingale differ by at most
`2ZV²(tolχ + ϖ(s − u))(8(1 + N)²4^N)²`. -/
theorem Pair_Run.pair_value (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) {N q : ℕ} {Z : ℝ}
    (hZ : 0 ≤ Z)
    (hN : ∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀).mass z)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) :
    ‖pair_val (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀).mass
        ((Z : ℂ) • pair_M E 𝔪 𝔟 ρ m g ℰ k ω r i₀ i₂) w -
      pair_mart E 𝔪 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w‖ ≤
      Z * (2 * V ^ 2 * (tolχ + ϖ * (gridTime g i₂ - gridTime g i₀)) * pair_vb N) := by
  obtain ⟨Er, hEr, hM⟩ := h.pair_tele
  set d₀ := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀ with hd₀
  set ε := tolχ + ϖ * (gridTime g i₂ - gridTime g i₀) with hε
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hEr 0 0)
  have hV0 : 0 < V := h.hY.trans_le h.Y_V
  rw [pair_mart_eq, hM, Matrix.mul_add, Matrix.add_mul, smul_add, pair_val_add, add_sub_cancel_left,
    pair_val_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ]
  refine mul_le_mul_of_nonneg_left ?_ hZ
  refine pair_val_entry hN (fun a b => ?_) w
  -- `√(βy) ≤ √2 V`
  have hβ : d₀.β ≤ V ^ 2 := by
    rw [(pair_ds_size E 𝔪 𝔟 ρ m g ℰ k ω r i₀).2]
    have h1 : remVar (1 / 𝔪) (gridTime g i₀) ≤ 1 := by
      unfold remVar
      have h2 : 1 / 𝔪 ≤ 1 := by rw [div_le_one (by linarith [h.h𝔪])]; exact h.h𝔪
      have h3 : Real.exp (-gridTime g i₀) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [stb_time_nonneg g i₀])
      exact (mul_le_mul h2 h3 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    have h4 := pow_le_pow_left₀ h.hY.le h.Y_V 2
    have h5 := sq_nonneg m.im
    nlinarith
  have hy : ∀ x, d₀.y x ≤ 3 / 2 := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans ((h.good i₀ h.start h.lt).2 x)
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self h.hY.ne'] at h1
    have h2 : d₀.y x = (d₀.ν x).im := rfl
    linarith [(abs_le.1 h1).2]
  have hR := (h.pair_nodes.2.2 i₀ le_rfl h.lt.le).2
  have hr : ∀ x, 0 ≤ fixed_r d₀ x ∧ fixed_r d₀ x ^ 2 ≤ 2 * V ^ 2 := fun x => by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have hy0 := (fixed_y_pos hR x).le
    rw [fixed_r, Real.sq_sqrt (mul_nonneg hR.1.le hy0)]
    calc _ ≤ V ^ 2 * (3 / 2) := mul_le_mul hβ (hy x) hy0 (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg V]
  have e : (pair_R d₀ * Er * pair_R d₀) a b = (fixed_r d₀ a : ℂ) * Er a b * (fixed_r d₀ b : ℂ) := by
    rw [pair_R, mul_diagonal, diagonal_mul]
  rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hr a).1,
    Real.norm_of_nonneg (hr b).1]
  have h6 : fixed_r d₀ a * fixed_r d₀ b ≤ 2 * V ^ 2 := by
    nlinarith [sq_nonneg (fixed_r d₀ a - fixed_r d₀ b), (hr a).2, (hr b).2]
  calc _ = fixed_r d₀ a * fixed_r d₀ b * ‖Er a b‖ := by ring
    _ ≤ 2 * V ^ 2 * ε := mul_le_mul h6 (hEr a b) (norm_nonneg _) (by positivity)

/-- §14.9: the bracket of the scalar grid martingale of two lists over a window is at most the
integral of the rate `Σ_j|ȳᵀ(ZD_sN(j)D_s)x̄|²`. -/
theorem Pair_Run.pair_bracket (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) {N q : ℕ} (Z : ℝ)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) :
    pair_brk E 𝔪 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w ≤ ∑ j ∈ Finset.range (i₂ - i₀),
      (gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) *
        pair_rate (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀)
          (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i₀ + j)) Z w := by
  obtain ⟨hst, hdr, hnd⟩ := h.pair_nodes
  have h1 := h.start
  have h3 := h.stop
  have h𝔪 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪
  rw [pair_brk, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  set i := i₀ + j with hi
  set d₀ := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀ with hd₀
  set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
  have hR : RootState d := (hnd i (by omega) (by omega)).2
  have hdet : IsUnit (1 - d.Qd).det := by
    have hh : 0 < d.h := div_pos hR.1 hR.2.1
    exact ((invBound_iff_opNormLe d (4 / 3) hh (fixed_y_pos hR)).mpr
      (stp_invCap (h.good i (by omega) (by omega)).1)).1
  set ri := remVar (1 / 𝔪) (gridTime g i) with hri
  have hri0 : 0 < ri := mul_pos hγ (Real.exp_pos _)
  have h5 := fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.2 l
    (Ωs := Ωs) E 𝔪 𝔟 ρ V m g ℰ k ω r i h.sym h.mono h𝔪 h.hY h.h𝔟 (by omega) (by omega)
    h.V_Y h.Y_V h.l_V (h.β_V i (by omega)) h.m_V h.ρ_pos h.ρ_le (h.some i (by omega) (by omega))
    (h.good i (by omega) (by omega))
  have hsr : ((Real.sqrt ri : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hri0).ne'
  have hder : ∀ y, pair_dG E 𝔪 𝔟 ρ m g ℰ k ω r i y = (-((Real.sqrt ri : ℝ) : ℂ)⁻¹) •
      (fixed_G d 0 * diagonal (fixed_p d y) * fixed_G d 0) := fun y => by
    ext a b
    have h6 := (h5.2.1 0 le_rfl a b).2.2 y
    rw [Matrix.smul_apply, pair_dG, of_apply, smul_eq_mul, neg_mul, ← mul_neg,
      eq_inv_mul_iff_mul_eq₀ hsr]
    exact h6
  have hcoef : ∀ y, ‖pair_coef E 𝔪 𝔟 ρ m g ℰ k ω r i₀ Z w i y‖ ^ 2 = ri⁻¹ *
      ‖pair_val d₀.mass ((Z : ℂ) • (ratioDiag d₀ d * d.Nxi y * ratioDiag d₀ d)) w‖ ^ 2 := by
    intro y
    have e : pair_coef E 𝔪 𝔟 ρ m g ℰ k ω r i₀ Z w i y = ((Real.sqrt ri : ℝ) : ℂ)⁻¹ *
        pair_val d₀.mass ((Z : ℂ) • (ratioDiag d₀ d * d.Nxi y * ratioDiag d₀ d)) w := by
      change pair_val d₀.mass ((Z : ℂ) •
        (pair_R d₀ * pair_dG E 𝔪 𝔟 ρ m g ℰ k ω r i y * pair_R d₀)) w = _
      rw [hder, Matrix.mul_smul, Matrix.smul_mul, pair_frozen_noise hR hdet, smul_neg, neg_smul,
        neg_neg, pair_val_smul, pair_val_smul, pair_val_smul]
      ring
    rw [e, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt hri0.le]
  simp only [hcoef]
  rw [← Finset.mul_sum]
  have h7 := (stb_stepVar g hγ.le i).2
  have h8 := pair_rate_nonneg d₀ d Z w
  change g.stepVarN (1 / 𝔪) i * (ri⁻¹ * pair_rate d₀ d Z w) ≤ _
  calc _ ≤ ri * (gridTime g (i + 1) - gridTime g i) * (ri⁻¹ * pair_rate d₀ d Z w) := by
        gcongr
    _ = (gridTime g (i + 1) - gridTime g i) * pair_rate d₀ d Z w := by field_simp
    _ = _ := rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The times of a window along the run: the nodes from `i₀` to `i₂` before a mesh point `f`. -/
theorem Pair_Run.pair_times (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) {f : ℝ}
    (hf : gridTime g i₂ ≤ f) : Pair_Times (pair_ds E 𝔪 𝔟 ρ m g ℰ k ω r i₀) (i₂ - i₀)
      (fun q => gridTime g (i₀ + q)) f := by
  have h1 := h.lt
  refine ⟨fun i _ => stb_time_mono g (by omega), fun i hi =>
    (stb_time_mono g (by omega)).trans hf, fun i _ => ?_⟩
  change m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (i₀ + i)) =
    m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (i₀ + 0)) * _
  simp only [remVar]
  rw [mul_assoc, mul_assoc, ← Real.exp_add]
  congr 3
  ring

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A window of the run from its states: the scale `𝔪` is constant, and the width decreases by the
factor `e^{−(s − u)} ≥ R^{−1}`. -/
theorem Pair_Run.pair_window (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂)
    {C₀ a M δ b CM A R : ℝ} {ζ : ℕ → ℝ} {p : ℕ}
    (hP : ∀ q ≤ i₂ - i₀, Pair_Par δ (ζ q) b p)
    (hS : ∀ q ≤ i₂ - i₀, Pair_State (pair_ds E 𝔪 𝔟 ρ m g ℰ k ω r i₀ q) C₀ a M δ (ζ q) b p CM A)
    (hR : Real.exp (gridTime g i₂ - gridTime g i₀) ≤ R) :
    Pair_Window (pair_ds E 𝔪 𝔟 ρ m g ℰ k ω r i₀) (i₂ - i₀) C₀ a M δ b ζ p CM A R := by
  have h1 := h.lt
  have T := h.pair_times le_rfl
  have hβ : 0 < (pair_ds E 𝔪 𝔟 ρ m g ℰ k ω r i₀ 0).β := (hS 0 (Nat.zero_le _)).root.1
  refine ⟨hP, hS, fun _ _ => rfl, fun i hi => ?_, fun i hi => ?_⟩
  · rw [T.β i hi]
    exact mul_le_of_le_one_right hβ.le (Real.exp_le_one_iff.2 (by linarith [T.ge i hi]))
  · rw [T.β i hi]
    have h2 : gridTime g (i₀ + i) ≤ gridTime g i₂ := stb_time_mono g (by omega)
    have h3 : 1 ≤ R * Real.exp (-(gridTime g (i₀ + i) - gridTime g (i₀ + 0))) := by
      calc (1 : ℝ) = Real.exp (gridTime g (i₀ + i) - gridTime g i₀) *
            Real.exp (-(gridTime g (i₀ + i) - gridTime g (i₀ + 0))) := by
              rw [← Real.exp_add, add_zero, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 ?_).trans hR) (Real.exp_pos _).le
            linarith
    calc _ = (pair_ds E 𝔪 𝔟 ρ m g ℰ k ω r i₀ 0).β * 1 := (mul_one _).symm
      _ ≤ (pair_ds E 𝔪 𝔟 ρ m g ℰ k ω r i₀ 0).β *
          (R * Real.exp (-(gridTime g (i₀ + i) - gridTime g (i₀ + 0)))) :=
          mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring

omit [NeZero l] in
/-- The lengths of the steps of a window add up to its length. -/
theorem pair_sum_steps (g : GridNodes n) {i₀ i₂ : ℕ} (h : i₀ ≤ i₂) :
    (∀ q < i₂ - i₀, 0 ≤ gridTime g (i₀ + (q + 1)) - gridTime g (i₀ + q)) ∧
      ∑ q ∈ Finset.range (i₂ - i₀), (gridTime g (i₀ + (q + 1)) - gridTime g (i₀ + q)) =
        gridTime g i₂ - gridTime g i₀ := by
  refine ⟨fun q _ => sub_nonneg.2 (stb_time_mono g (by omega)), ?_⟩
  rw [Finset.sum_range_sub (fun q => gridTime g (i₀ + q)), add_zero, Nat.add_sub_cancel' h]

end Run

/-! ### Distant pairs -/

section Heavy

variable {l : ℕ} [NeZero l] {d : RespData l} {C₀ a M δ ζ b CM A : ℝ} {k : ℕ}

/-- The bound `(1 + C_M)²M^{14a}` for the weight `H₁` of the pairs that need a test. -/
def pair_far (M a CM : ℝ) : ℝ := (1 + CM) ^ 2 * (M ^ a) ^ 14

/-- §14.9: a pair of rectangles with `H₁(ρ_IJ) ≥ (1 + C_M)²M^{14a}` satisfies
`w₁(ρ_IJ)‖1_JC1_I‖_mix ≤ 1` by the fourth moment `∫H₁⁵D² ≤ C_M`, so its line in (14.18) [wa:pair]
needs no test. -/
theorem Pair_State.pair_heavy (S : Pair_State d C₀ a M δ ζ b k CM A) (P : Pair_Par δ ζ b k)
    {I J : Finset (Site l)} (h : pair_far M a CM ≤ pair_H δ ζ b k (rhoPair d I J)) :
    MixLe d.mass (((pair_W δ ζ b k (rhoPair d I J) : ℝ) : ℂ) • (restr J * d.C * restr I)) 1 := by
  obtain ⟨-, hc, -⟩ := pair_ward d S.root
  obtain ⟨hcard, hmass, -, hK⟩ := S.size
  have hCM := (S.pair_J P).2.2
  have hM0 : 0 < M := by linarith [S.M_gt]
  set L := M ^ a with hL
  have hL1 : 1 ≤ L := le_trans (by
    have : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
    exact_mod_cast this) hcard
  have hL0 : 0 < L := by linarith
  have hLn : M ^ (-a) = L⁻¹ := Real.rpow_neg hM0.le _
  rw [hLn] at hmass
  set H := pair_H δ ζ b k (rhoPair d I J) with hH
  have hr0 := pair_rhoPair_nonneg d I J
  have hH1 : 1 ≤ H := pair_one_le_H P.δ_pos.le hr0
  have hH0 : 0 < H := by linarith
  have hW0 : 0 ≤ pair_W δ ζ b k (rhoPair d I J) := pair_W_nonneg P.δ_pos.le hr0
  have hWH : pair_W δ ζ b k (rhoPair d I J) ≤ H := pair_W_le_H
  have hLinv : 0 < L⁻¹ := by positivity
  have hmain : ∀ x z, ‖(((pair_W δ ζ b k (rhoPair d I J) : ℝ) : ℂ) •
      (restr J * d.C * restr I)) x z‖ ≤ (L ^ 2)⁻¹ := by
    intro x z
    have e : (restr J * d.C * restr I) x z =
        (if x ∈ J then 1 else 0) * d.C x z * (if z ∈ I then 1 else 0) := by
      rw [restr, restr, mul_diagonal, diagonal_mul]
    rw [Matrix.smul_apply, e, norm_smul, Complex.norm_real, Real.norm_of_nonneg hW0]
    by_cases hx : x ∈ J
    swap
    · simp only [hx, ↓reduceIte, zero_mul, norm_zero, mul_zero]; positivity
    by_cases hz : z ∈ I
    swap
    · simp only [hz, ↓reduceIte, mul_zero, norm_zero]; positivity
    simp only [hx, hz, ↓reduceIte, one_mul, mul_one]
    -- the pointwise bound of `D` from the fourth moment
    have hD0 := (pair_D_symm S.root x z).2
    have hHr : H ≤ pair_H δ ζ b k (d.rho x z) := by
      refine P.pair_H_mono hr0 ?_
      rw [pair_rho_comm]; exact pair_rhoPair_le d hz hx
    have h1 : d.mass z * H ^ 5 * d.D x z ^ 2 ≤ CM := by
      refine le_trans ?_ (S.moment x)
      refine le_trans ?_ (Finset.single_le_sum (f := fun z => d.mass z *
        pair_H δ ζ b k (d.rho x z) ^ 5 * d.D x z ^ 2) (fun z _ => ?_) (Finset.mem_univ z))
      · have := (hc z).le
        gcongr
      · have h2 := pair_one_le_H (ζ := ζ) (b := b) (k := k) P.δ_pos.le (pair_rho_nonneg d x z)
        have := (hc z).le
        positivity
    have hcx := hc x
    have hcz := hc z
    have hK0 := S.root.2.1
    -- the fourth power of the entry
    have h3 : (H * ‖d.C x z‖) ^ 4 ≤ L ^ 5 * CM / H := by
      have e1 : (H * ‖d.C x z‖) ^ 4 = d.m ^ 2 * d.mass x ^ 2 * d.mass z *
          (d.mass z * H ^ 5 * d.D x z ^ 2) / H := by
        rw [mul_pow, show ‖d.C x z‖ ^ 4 = (‖d.C x z‖ ^ 2) ^ 2 by ring, pair_C_sq S.root]
        field_simp
      rw [e1]
      have h4 : d.m ^ 2 * d.mass x ^ 2 * d.mass z ≤ L ^ 5 := by
        calc _ ≤ L ^ 2 * L ^ 2 * L := by
              have := (hmass x).2
              have := (hmass z).2
              gcongr
          _ = _ := by ring
      have h5 : 0 ≤ d.mass z * H ^ 5 * d.D x z ^ 2 := by positivity
      gcongr
    have h6 : L ^ 5 * CM / H ≤ ((L ^ 2)⁻¹) ^ 4 := by
      rw [div_le_iff₀ hH0, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      refine le_trans ?_ h
      rw [pair_far]
      have h7 : L ^ 13 ≤ L ^ 14 := pow_le_pow_right₀ hL1 (by norm_num)
      have h8 : CM ≤ (1 + CM) ^ 2 := by nlinarith
      calc L ^ 5 * CM * (L ^ 2) ^ 4 = CM * L ^ 13 := by ring
        _ ≤ (1 + CM) ^ 2 * L ^ 14 := by gcongr
    refine (mul_le_mul_of_nonneg_right hWH (norm_nonneg _)).trans ?_
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (h3.trans h6)
  have hS : ∑ x, 1 / d.mass x ≤ L ^ 2 := by
    calc _ ≤ ∑ _x : Site l, L := Finset.sum_le_sum fun x _ => by
          rw [one_div]; exact inv_le_of_inv_le₀ hL0 (hmass x).1
      _ = Fintype.card (Site l) * L := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ L * L := by gcongr
      _ = _ := by ring
  refine pair_mix_le hc (pair_mix_entry hc (by positivity) hmain hS (one_le_pow₀ hL1)) (le_of_eq ?_)
  field_simp

/-- §14.9: the relative size `(1 + log M)/√K` of the drift is small against `A_u^{−2.2}` for large
`K`, when `A_u ≤ CK^{.17}` and `1 + log M ≤ C(1 + log K)`. -/
theorem pair_drift_small (C θ₀ : ℝ) (hC : 1 ≤ C) (hθ : 0 < θ₀) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ K Au M : ℝ, K₀ ≤ K → 1 ≤ Au → Au ≤ C * K ^ (0.17 : ℝ) → 1 < M →
      1 + Real.log M ≤ C * (1 + Real.log K) →
      Au ^ (2.2 : ℝ) * ((1 + Real.log M) / Real.sqrt K) ≤ θ₀ := by
  have hC0 : 0 < C := by linarith
  set D := C ^ (2.2 : ℝ) * (C * 11) with hD
  have hD0 : 0 < D := by positivity
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.026)).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < θ₀ / D))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro K Au M hK hAu hAuK hM hlM
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := by linarith
  have h2 : K ^ (-(0.026 : ℝ)) ≤ θ₀ / D := hB K ((le_max_right _ _).trans hK)
  have h3 : 1 + Real.log K ≤ 11 * K ^ (0.1 : ℝ) := by
    have h4 := Real.log_le_rpow_div hK0.le (by norm_num : (0 : ℝ) < 0.1)
    have h5 : 1 ≤ K ^ (0.1 : ℝ) := Real.one_le_rpow hK1 (by norm_num)
    have h6 : K ^ (0.1 : ℝ) / 0.1 = 10 * K ^ (0.1 : ℝ) := by ring
    linarith
  have hlog := Real.log_pos hM
  have h7 : Au ^ (2.2 : ℝ) ≤ C ^ (2.2 : ℝ) * K ^ (0.374 : ℝ) := by
    refine (Real.rpow_le_rpow (by linarith) hAuK (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hK0.le _), ← Real.rpow_mul hK0.le]
    norm_num
  have h8 : (1 + Real.log M) / Real.sqrt K ≤ C * 11 * K ^ (-(0.4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, div_le_iff₀ (Real.rpow_pos_of_pos hK0 _), mul_assoc, ← Real.rpow_add hK0]
    refine hlM.trans ?_
    calc _ ≤ C * (11 * K ^ (0.1 : ℝ)) := by gcongr
      _ = _ := by rw [mul_assoc]; norm_num
  calc _ ≤ C ^ (2.2 : ℝ) * K ^ (0.374 : ℝ) * (C * 11 * K ^ (-(0.4 : ℝ))) :=
        mul_le_mul h7 h8 (by positivity) (by positivity)
    _ = D * K ^ (-(0.026 : ℝ)) := by
        rw [hD, show (-(0.026 : ℝ)) = 0.374 + -(0.4 : ℝ) by norm_num, Real.rpow_add hK0]; ring
    _ ≤ D * (θ₀ / D) := by gcongr
    _ = θ₀ := by field_simp

end Heavy

/-! ### First contact on a path -/

section Contact

/-- §14.9: lists with a value of `Z𝓜` at least `v` have a scalar grid martingale at least `v/2`,
when the grid error is at most `v/2`; their bracket is at most the integrated rate. -/
theorem Pair_Run.pair_lists {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {E 𝔪 𝔟 ρ V ϖ tolχ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {r i₀ i₂ : ℕ}
    (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) {N q : ℕ} {Z v B : ℝ} (hZ : 0 ≤ Z)
    (hN : ∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀).mass z)
    (hv : Z * (2 * V ^ 2 * (tolχ + ϖ * (gridTime g i₂ - gridTime g i₀)) * pair_vb N) ≤ v / 2)
    {w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)}
    (h1 : v ≤ ‖pair_val (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀).mass
      ((Z : ℂ) • pair_M E 𝔪 𝔟 ρ m g ℰ k ω r i₀ i₂) w‖)
    (h2 : ∑ j ∈ Finset.range (i₂ - i₀), (gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) *
      pair_rate (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀)
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i₀ + j)) Z w ≤ B) :
    v / 2 ≤ ‖pair_mart E 𝔪 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w‖ ∧
      pair_brk E 𝔪 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w ≤ B := by
  refine ⟨?_, (h.pair_bracket Z w).trans h2⟩
  have h3 := h.pair_value hZ hN w
  have h4 := norm_sub_norm_le (pair_val (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀).mass
    ((Z : ℂ) • pair_M E 𝔪 𝔟 ρ m g ℰ k ω r i₀ i₂) w) (pair_mart E 𝔪 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w)
  linarith

/-- The prior of the two lists is nonnegative. -/
theorem pair_prior2_nonneg {l : ℕ} [NeZero l] (N m : ℕ) (I J : Finset (Site l))
    (w : (Fin m → Pair_Label l N) × (Fin m → Pair_Label l N)) : 0 ≤ pair_prior2 N m I J w :=
  mul_nonneg (pair_pi_nonneg (pair_prior_law I).1 _) (pair_pi_nonneg (pair_prior_law J).1 _)

open Classical in
/-- §14.9, **a first contact on a pair of rectangles**. On a path that satisfies `Pair_Run` over a
window from `u = t(i₀)` to `s = t(i₂)`, let the pair line (14.18) [wa:pair] hold at `u` with the
ratio `r`, and let it fail at `s` for the pair `I, J` with the allowance `A_s`. Let `f ≥ s` be a
mesh point with `k(f − u) ≤ 100`, and let `Z = w₁(ρ_IJ(f))`. Then the lists of `m = ⌊K/A_u^μ⌋` draws
on which the scalar grid martingale is at least `U/16`, `U = A_u^{2.2}`, with bracket at most
`4C₁(U²/m)(s − u)` have prior weight at least `e^{−13m}`, and `m ≥ K^{.25}`. The constant `C₁`
depends on the gap constant, the low moment `C_L`, `R` and `κ`; the floor `B₀` is chosen after
`δ₁` and `C_M`; and `K` is large after `C`. -/
theorem pair_run_pair (C₀ CL R κ : ℝ) (hC₀ : 1 ≤ C₀) (hR : 1 ≤ R) (hκ : 1 ≤ κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (a δ CM b θ μ : ℝ), 0 < a → 0 < δ → 0 ≤ CM →
    Pair_Exp (pair_sig b) θ μ → ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ C : ℝ, 1 ≤ C → ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 𝔟 ρ V ϖ tolχ : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (kj : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (st i₀ i₂ : ℕ)
      (M ζm s₁ A Au As r f : ℝ) (k N : ℕ) (I J : Finset (Site l)),
      let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ kj ω st
      let ζ := fun q => zetaRamp ζm s₁ (gridTime g (i₀ + q))
      let T := gridTime g i₂ - gridTime g i₀
      let Z := pair_test (d i₀) δ b ζm s₁ k (gridTime g i₀) f I J
      let q := ⌊(d i₀).m / Au ^ μ⌋₊
      Pair_Run E 𝔪 𝔟 ρ m g ℰ kj ω st V ϖ tolχ i₀ i₂ →
      Pair_Window (pair_ds E 𝔪 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) C₀ a M δ b ζ k CM A R →
      (∀ j < i₂ - i₀, Pair_Low (d (i₀ + j)) δ (ζ j) b CL) →
      gridTime g i₂ ≤ f → T ≤ R → 0 ≤ ζm → 200 ≤ k → k * (f - gridTime g i₀) ≤ 100 →
      (f - gridTime g i₂) / 2 * (k + pair_far M a CM) ≤ 1 / 101 →
      B₀ ≤ Au → 1 ≤ As → A ≤ κ * Au → Au ≤ Real.exp (0.0095 * T) * As →
      0 ≤ r → (r ≤ 1 / 128 ∨ r ≤ 1 ∧ 10 ≤ k * (f - gridTime g i₀)) →
      K₀ ≤ (d i₀).m → Au ≤ C * (d i₀).m ^ (0.17 : ℝ) →
      1 + Real.log M ≤ C * (1 + Real.log (d i₀).m) →
      (1 + N : ℝ) ≤ C * (1 + Real.log (d i₀).m) → (d i₀).m ≤ 2 ^ N →
      (∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (d i₀).mass z) →
      pair_far M a CM * (2 * V ^ 2 * (tolχ + ϖ * T) * pair_vb N) ≤ 1 / 16 →
      (∀ I' J', Pair_Rect (d i₀) 1 I' → Pair_Rect (d i₀) 1 J' → MixLe (d i₀).mass
        (((pair_W δ (zetaRamp ζm s₁ (gridTime g i₀)) b k (rhoPair (d i₀) I' J') : ℝ) : ℂ) •
          (restr J' * (d i₀).C * restr I')) (r * Au ^ (2.2 : ℝ))) →
      Pair_Rect (d i₂) 1 I → Pair_Rect (d i₂) 1 J →
      ¬ MixLe (d i₂).mass
        (((pair_W δ (zetaRamp ζm s₁ (gridTime g i₂)) b k (rhoPair (d i₂) I J) : ℝ) : ℂ) •
          (restr J * (d i₂).C * restr I)) (As ^ (2.2 : ℝ)) →
      (d i₀).m ^ (0.25 : ℝ) ≤ q ∧ Real.exp (-(13 * q : ℝ)) ≤
        ∑ w ∈ Finset.univ.filter (fun w =>
            Au ^ (2.2 : ℝ) / 16 ≤ ‖pair_mart E 𝔪 𝔟 ρ m g ℰ kj ω st i₀ i₂ Z w‖ ∧
            pair_brk E 𝔪 𝔟 ρ m g ℰ kj ω st i₀ i₂ Z w ≤
              4 * (C₁ * (Au ^ (2.2 : ℝ)) ^ 2 / q * T)),
          pair_prior2 N q I J w := by
  obtain ⟨C₁, hC₁, hW⟩ := pair_weight_pair C₀ CL R κ hR hκ
  refine ⟨C₁, hC₁, ?_⟩
  intro a δ CM b θ μ ha hδ hCM hE
  obtain ⟨θ₀, hθ₀, hdet⟩ := pair_detect_pair C₀ a δ CM R κ hC₀ ha hR hκ
  obtain ⟨Cb, hCb, hbd⟩ := pair_window_bounds C₀ a δ CM R hC₀ ha hR hCM
  set κ' := κ ^ (2.2 : ℝ) with hκ'
  have hκ1 : 1 ≤ κ' := Real.one_le_rpow hκ (by norm_num)
  set Cs := max 1 (Cb * κ' * (1 + κ' * θ₀)) with hCs
  obtain ⟨g₀, hg₀, hg₁, hW⟩ := hW Cs (le_max_left _ _)
  obtain ⟨B₀, hB₀, hW⟩ := hW b θ μ δ CM hE hδ
  refine ⟨B₀, hB₀, fun C hC => ?_⟩
  obtain ⟨K₁, hK₁, hW⟩ := hW C hC
  obtain ⟨K₂, hK₂, hsm⟩ := pair_drift_small C θ₀ hC hθ₀
  refine ⟨max (max K₁ K₂) (1 / g₀), hK₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ V ϖ tolχ m g ℰ kj ω st i₀ i₂ M ζm s₁ A Au As r f k N I J d ζ T Z q h
    W hL hf hTR hζ hk hkf hmesh hAu hAs hAκ hcap hr hrr hK hAuK hlM hNK hKN hN htol hinit hI hJ hcon
  have h02 := h.lt
  have e2 : i₀ + (i₂ - i₀) = i₂ := by omega
  have hAu1 : 1 ≤ Au := hB₀.trans hAu
  have hAu0 : 0 < Au := by linarith
  have hU1 : 1 ≤ Au ^ (2.2 : ℝ) := Real.one_le_rpow hAu1 (by norm_num)
  have S0 := W.state 0 (Nat.zero_le _)
  have hc0 := (pair_ward _ S0.root).2.1
  have hh0 : 0 < (d i₀).h := div_pos S0.root.1 S0.root.2.1
  have P2 := W.par (i₂ - i₀) le_rfl
  have S2 := W.state (i₂ - i₀) le_rfl
  have hA0 : 0 ≤ A := by linarith [S0.A_ge]
  have hK1 : K₁ ≤ (d i₀).m := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK2 : K₂ ≤ (d i₀).m := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK3 : 1 / g₀ ≤ (d i₀).m := (le_max_right _ _).trans hK
  obtain ⟨hΔ, hΔs⟩ := pair_sum_steps g h02.le
  have T' := h.pair_times hf
  have hϑ := hsm (d i₀).m Au M hK2 hAu1 hAuK S0.M_gt hlM
  -- the pair in contact is not distant
  have hHfar : pair_H δ (ζ (i₂ - i₀)) b k (rhoPair (d i₂) I J) ≤ pair_far M a CM := by
    by_contra hcon'
    have h1 := S2.pair_heavy P2 (I := I) (J := J)
      (by change _ ≤ pair_H _ _ _ _ (rhoPair (d (i₀ + (i₂ - i₀))) I J)
          rw [e2]; exact (not_le.1 hcon').le)
    simp only [ζ, pair_ds, e2] at h1
    exact hcon (pair_mix_le (pair_ward _ (h.pair_nodes.2.2 i₂ h02.le le_rfl).2).2.1 h1
      (Real.one_le_rpow hAs (by norm_num)))
  have hρ0 := pair_rhoPair_nonneg (d i₂) I J
  -- the weight of the test
  have hZ0 : 0 ≤ Z :=
    pair_W_nonneg hδ.le (mul_nonneg (Real.exp_pos _).le (pair_rhoPair_nonneg _ _ _))
  have hZfar : Z ≤ pair_far M a CM := by
    have h1 := T'.pair_test_node (b := b) (i := i₂ - i₀) s₁ k hδ.le hζ P2.b_pos.le le_rfl rfl I J
    simp only [pair_ds, e2, add_zero] at h1
    refine (h1.trans (mul_le_of_le_one_left (pair_W_nonneg hδ.le hρ0)
      (Real.exp_le_one_iff.2 ?_))).trans (pair_W_le_H.trans ?_)
    · have : 0 ≤ (k : ℝ) * (f - gridTime g i₂) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
      linarith
    · simpa only [ζ, e2] using hHfar
  have hmesh' : (f - gridTime g i₂) / 2 * (k + (δ * rhoPair (d i₂) I J) ^ b) ≤ 1 / 101 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by linarith)) hmesh
    refine le_trans ?_ hHfar
    have hx : 0 ≤ δ * rhoPair (d i₂) I J := mul_nonneg hδ.le hρ0
    have h1 : (δ * rhoPair (d i₂) I J) ^ b ≤ 1 + (δ * rhoPair (d i₂) I J) ^ k := by
      rcases le_total (δ * rhoPair (d i₂) I J) 1 with h2 | h2
      · exact (Real.rpow_le_one hx h2 P2.b_pos.le).trans (by linarith [pow_nonneg hx k])
      · have h3 := Real.rpow_le_rpow_of_exponent_le h2
          (show b ≤ (k : ℝ) by
            have : (200 : ℝ) ≤ k := by exact_mod_cast hk
            linarith [P2.b_lt])
        rw [Real.rpow_natCast] at h3
        linarith
    refine h1.trans ?_
    unfold pair_H pair_W
    refine add_le_add le_rfl (le_mul_of_one_le_right (pow_nonneg hx k) (Real.one_le_exp ?_))
    exact Real.rpow_nonneg (mul_nonneg (mul_nonneg hδ.le P2.ζ_nonneg) hρ0) _
  -- the detection
  have hwit := hdet l (pair_ds E 𝔪 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) M b ζm s₁ k A
    (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) (fun j => gridTime g (i₀ + j)) f Au
    As r W T' hΔ (hΔs.trans_le hTR) hζ hk hkf hAu1 (by linarith) hAκ
    (by simp only [e2, add_zero]; exact hcap) hr hrr hϑ hinit I J
    (by simp only [pair_ds, e2]; exact hI) (by simp only [pair_ds, e2]; exact hJ)
    (by simp only [pair_ds, e2]; exact hmesh') (by simp only [pair_ds, e2]; exact hcon)
  -- the two bounds of (14.19)
  have hadm : pair_adm (pair_ds E 𝔪 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) δ b ζ k I J Z := by
    refine T'.pair_adm_test s₁ hδ.le hζ P2.b_pos.le hk hkf W.m_eq hh0 ?_ ?_
    · exact T'.pair_eligible (i := i₂ - i₀) le_rfl rfl hh0 (by simp only [pair_ds, e2]; exact hI)
    · exact T'.pair_eligible (i := i₂ - i₀) le_rfl rfl hh0 (by simp only [pair_ds, e2]; exact hJ)
  obtain ⟨hmix, hcol⟩ := (hbd l (pair_ds E 𝔪 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) M b ζ k A
    (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) W hΔ
    (hΔs.trans_le hTR)).pair_scaled hc0 hZ0 hadm
  have hA2 : A ^ (2.2 : ℝ) ≤ κ' * Au ^ (2.2 : ℝ) := by
    rw [hκ', ← Real.mul_rpow (by linarith) hAu0.le]
    exact Real.rpow_le_rpow hA0 hAκ (by norm_num)
  have hlog := Real.log_pos S0.M_gt
  set ϑ := (1 + Real.log M) / Real.sqrt (d i₀).m with hϑd
  have hϑ0 : 0 ≤ ϑ := by positivity
  have hAϑ : A ^ (2.2 : ℝ) * ϑ ≤ κ' * θ₀ := by
    calc _ ≤ κ' * Au ^ (2.2 : ℝ) * ϑ := by gcongr
      _ = κ' * (Au ^ (2.2 : ℝ) * ϑ) := by ring
      _ ≤ _ := by gcongr
  have hκθ : 0 ≤ κ' * θ₀ := by positivity
  have hf1 : Cb * A ^ (2.2 : ℝ) * (1 + A ^ (2.2 : ℝ) * ϑ) ≤ Cs * Au ^ (2.2 : ℝ) := by
    calc _ ≤ Cb * (κ' * Au ^ (2.2 : ℝ)) * (1 + κ' * θ₀) := by gcongr
      _ = Cb * κ' * (1 + κ' * θ₀) * Au ^ (2.2 : ℝ) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hf2 : Cb * (1 + A ^ (2.2 : ℝ) * ϑ) ≤ Cs := by
    calc _ ≤ Cb * κ' * (1 + κ' * θ₀) := by
          refine mul_le_mul (le_mul_of_one_le_right hCb.le hκ1) (by linarith) ?_ (by positivity)
          have := Real.rpow_nonneg hA0 (2.2 : ℝ)
          positivity
      _ ≤ _ := le_max_right _ _
  have hNg : (2 : ℝ) ^ (-(N : ℝ)) ≤ g₀ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    exact inv_le_of_inv_le₀ hg₀ (by rw [← one_div]; exact hK3.trans hKN)
  obtain ⟨hm, hfin⟩ := hW l (pair_ds E 𝔪 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) a M ζ k A Au Z
    (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) I J
    ((Z : ℂ) • pair_M E 𝔪 𝔟 ρ m g ℰ kj ω st i₀ i₂) N W hL hk hΔ hadm hAu hAκ hK1 hAuK hNK hNg hN
    (pair_mix_le hc0 hmix hf1) (fun z hz => (hcol z hz).trans
      (mul_le_mul_of_nonneg_right hf2 (Real.sqrt_nonneg _))) hwit
  refine ⟨hm, hfin.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
    fun w _ _ => pair_prior2_nonneg _ _ _ _ w)⟩
  obtain ⟨-, w1, w2⟩ := Finset.mem_filter.1 hw
  simp only [hΔs] at w2
  have hT0 : 0 ≤ 2 * V ^ 2 * (tolχ + ϖ * T) * pair_vb N := by
    have h1 := h.pair_value (N := N) (q := q) (Z := 1) zero_le_one hN w
    rw [one_mul] at h1
    exact (norm_nonneg _).trans h1
  have hv : Z * (2 * V ^ 2 * (tolχ + ϖ * T) * pair_vb N) ≤ Au ^ (2.2 : ℝ) / 8 / 2 := by
    refine (mul_le_mul_of_nonneg_right hZfar hT0).trans (htol.trans ?_)
    linarith
  obtain ⟨g1, g2⟩ := h.pair_lists hZ0 hN hv w1 w2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith, g2⟩

open Classical in
/-- §14.9, **a first contact with the global bound**. On a path that satisfies `Pair_Run` over a
window from `u = t(i₀)` to `s = t(i₂)`, let `‖C‖_mix ≤ rA_u²` at `u` and let `‖C‖_mix ≤ A_s²` fail
at `s`. Then two rectangles `B, B'` of the list have the following property: the lists of
`m = ⌊K/A_u^μ⌋` draws, `4 ≤ μ ≤ 4.4`, on which the scalar grid martingale is at least
`A_u²/1600000` with bracket at most `4C₁(A_u⁸/K)(s − u)` have prior weight at least
`e^{−13m(1 + log A_u)}`, and `m ≥ K^{.25}`. -/
theorem pair_run_global (C₀ a δ CM R κ : ℝ) (k : ℕ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hR : 1 ≤ R)
    (hκ : 1 ≤ κ) (hδ : 0 < δ) (hCM : 0 ≤ CM) (hk : 5 ≤ k) :
    ∃ C₁ B₀ : ℝ, 0 < C₁ ∧ 1 ≤ B₀ ∧ ∀ C : ℝ, 1 ≤ C → ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 𝔟 ρ V ϖ tolχ : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (kj : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (st i₀ i₂ : ℕ)
      (M b CL μ : ℝ) (ζ : ℕ → ℝ) (A Au As r : ℝ) (N : ℕ),
      let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ kj ω st
      let T := gridTime g i₂ - gridTime g i₀
      let q := ⌊(d i₀).m / Au ^ μ⌋₊
      Pair_Run E 𝔪 𝔟 ρ m g ℰ kj ω st V ϖ tolχ i₀ i₂ →
      Pair_Window (pair_ds E 𝔪 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) C₀ a M δ b ζ k CM A R →
      (∀ j < i₂ - i₀, Pair_Low (d (i₀ + j)) δ (ζ j) b CL) → T ≤ R → 4 ≤ μ → μ ≤ 4.4 →
      B₀ ≤ Au → 0 ≤ As → A ≤ κ * Au → Au ≤ Real.exp (0.0095 * T) * As →
      (r ≤ 1 / 2 ∨ r ≤ 1 ∧ 2 ≤ T) →
      K₀ ≤ (d i₀).m → Au ≤ C * (d i₀).m ^ (0.17 : ℝ) →
      1 + Real.log M ≤ C * (1 + Real.log (d i₀).m) →
      (1 + N : ℝ) ≤ C * (1 + Real.log (d i₀).m) →
      (∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (d i₀).mass z) →
      2 * V ^ 2 * (tolχ + ϖ * T) * pair_vb N ≤ 1 / 1600000 →
      MixLe (d i₀).mass (d i₀).C (r * Au ^ 2) → ¬ MixLe (d i₂).mass (d i₂).C (As ^ 2) →
      (d i₀).m ^ (0.25 : ℝ) ≤ q ∧ ∃ B ∈ pair_list l, ∃ B' ∈ pair_list l,
        Real.exp (-(13 * q * (1 + Real.log Au) : ℝ)) ≤
        ∑ w ∈ Finset.univ.filter (fun w =>
            Au ^ 2 / 1600000 ≤ ‖pair_mart E 𝔪 𝔟 ρ m g ℰ kj ω st i₀ i₂ 1 w‖ ∧
            pair_brk E 𝔪 𝔟 ρ m g ℰ kj ω st i₀ i₂ 1 w ≤ 4 * (C₁ * Au ^ 8 / (d i₀).m * T)),
          pair_prior2 N q B B' w := by
  obtain ⟨ε₀, B₁, θ₀, hε₀, hB₁, hθ₀, hdet⟩ := pair_detect_global C₀ a δ CM R κ k hC₀ ha hR hκ hδ hk
  obtain ⟨Cb, hCb, hbd⟩ := pair_window_bounds C₀ a δ CM R hC₀ ha hR hCM
  set Cs := max 1 (Cb * κ ^ 2 * (1 + κ * θ₀)) with hCs
  obtain ⟨C₁, hC₁, hW⟩ := pair_weight_global C₀ CM R κ Cs ε₀ hR hκ (le_max_left _ _) hε₀
  refine ⟨C₁, max B₁ (1 / ε₀), hC₁, hB₁.trans (le_max_left _ _), fun C hC => ?_⟩
  obtain ⟨K₁, hK₁, hW⟩ := hW C hC
  obtain ⟨K₂, hK₂, hsm⟩ := pair_drift_small C θ₀ hC hθ₀
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ V ϖ tolχ m g ℰ kj ω st i₀ i₂ M b CL μ ζ A Au As r N d T q h W hL hTR
    hμ hμ' hAu hAs hAκ hcap hrr hK hAuK hlM hNK hN htol hinit hcon
  have h02 := h.lt
  have e2 : i₀ + (i₂ - i₀) = i₂ := by omega
  have hAuB : B₁ ≤ Au := (le_max_left _ _).trans hAu
  have hAu1 : 1 ≤ Au := hB₁.trans hAuB
  have hAu0 : 0 < Au := by linarith
  have S0 := W.state 0 (Nat.zero_le _)
  have hc0 := (pair_ward _ S0.root).2.1
  have hA0 : 0 ≤ A := by linarith [S0.A_ge]
  have hK1 : K₁ ≤ (d i₀).m := (le_max_left _ _).trans hK
  have hK2 : K₂ ≤ (d i₀).m := (le_max_right _ _).trans hK
  obtain ⟨hΔ, hΔs⟩ := pair_sum_steps g h02.le
  have T' := h.pair_times le_rfl
  have hϑ := hsm (d i₀).m Au M hK2 hAu1 hAuK S0.M_gt hlM
  have hlog := Real.log_pos S0.M_gt
  set ϑ := (1 + Real.log M) / Real.sqrt (d i₀).m with hϑd
  have hϑ0 : 0 ≤ ϑ := by positivity
  have hAuϑ : Au * ϑ ≤ θ₀ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hϑ0) hϑ
    calc Au = Au ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hAu1 (by norm_num)
  have hϑ1 : ϑ ≤ θ₀ := (le_mul_of_one_le_left hϑ0 hAu1).trans hAuϑ
  obtain ⟨B, B', hB, hB', -, -, hmB, hmB', hwit⟩ := hdet l (pair_ds E 𝔪 𝔟 ρ m g ℰ kj ω st i₀)
    (i₂ - i₀) M b ζ A (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j))
    (fun j => gridTime g (i₀ + j)) (gridTime g i₂) Au As r W T' hΔ (hΔs.trans_le hTR) hAuB hAs hAκ
    (by simp only [e2, add_zero]; exact hcap) (by simp only [e2, add_zero]; exact hrr) hϑ1 hinit
    (by simp only [pair_ds, e2]; exact hcon)
  obtain ⟨hmix, hcol, -⟩ := hbd l (pair_ds E 𝔪 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) M b ζ k A
    (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) W hΔ (hΔs.trans_le hTR)
  have hκθ : 0 ≤ κ * θ₀ := by positivity
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  have hf1 : Cb * A ^ 2 * (1 + ϑ) ≤ Cs * Au ^ 2 := by
    have h1 : ϑ ≤ κ * θ₀ := hϑ1.trans (le_mul_of_one_le_left hθ₀.le hκ)
    calc _ ≤ Cb * (κ * Au) ^ 2 * (1 + κ * θ₀) := by gcongr
      _ = Cb * κ ^ 2 * (1 + κ * θ₀) * Au ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hf2 : Cb * (1 + A * ϑ) ≤ Cs := by
    have h1 : A * ϑ ≤ κ * θ₀ := by
      calc _ ≤ κ * Au * ϑ := by gcongr
        _ = κ * (Au * ϑ) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ Cb * κ ^ 2 * (1 + κ * θ₀) :=
          mul_le_mul (le_mul_of_one_le_right hCb.le hκ2) (by linarith) (by positivity)
            (by positivity)
      _ ≤ _ := le_max_right _ _
  have hεA : 1 ≤ ε₀ * Au ^ 3 := by
    have h1 : 1 ≤ ε₀ * Au := by
      have := (le_max_right _ _).trans hAu
      rwa [div_le_iff₀' hε₀] at this
    have h2 : Au ≤ Au ^ 3 := le_self_pow₀ hAu1 (by norm_num)
    exact h1.trans (by gcongr)
  obtain ⟨hm, hfin⟩ := hW l (pair_ds E 𝔪 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) a M δ b CL μ ζ k A Au
    (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) B B'
    (pair_M E 𝔪 𝔟 ρ m g ℰ kj ω st i₀ i₂) N W hL hΔ hμ hμ' hAu1 hεA hAκ hK1 hAuK hNK hN hmB hmB'
    (pair_mix_le hc0 hmix hf1) (fun z => (hcol z).trans
      (mul_le_mul_of_nonneg_right hf2 (Real.sqrt_nonneg _))) hwit
  refine ⟨hm, B, hB, B', hB', hfin.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
    fun w _ _ => pair_prior2_nonneg _ _ _ _ w)⟩
  obtain ⟨-, w1, w2⟩ := Finset.mem_filter.1 hw
  simp only [hΔs] at w2
  have hv : 1 * (2 * V ^ 2 * (tolχ + ϖ * T) * pair_vb N) ≤ Au ^ 2 / 800000 / 2 := by
    rw [one_mul]
    refine htol.trans ?_
    linarith [one_le_pow₀ (n := 2) hAu1]
  obtain ⟨g1, g2⟩ := h.pair_lists zero_le_one hN hv
    (by rw [Complex.ofReal_one, one_smul]; exact w1) w2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith, g2⟩

/-- §14.9, the exponent `t²/(2σ²)` of the maximal inequality on pairs at half of the detected value
`U/16` and the bracket `σ² = 4C₁(U²/m)T`: at least `qm` for `k ≥ 819200C₁q` and `kT ≤ 100`. -/
theorem pair_run_exponent_pair {C₁ U T q : ℝ} {k m : ℕ} (hC₁ : 0 < C₁) (hU : 0 < U) (hm : 0 < m)
    (hT : 0 < T) (hkT : k * T ≤ 100) (hk : 819200 * C₁ * q ≤ k) :
    q * m ≤ (U / 32) ^ 2 / (2 * (4 * (C₁ * U ^ 2 / m * T))) := by
  have h := pair_exponent_pair (q := 16 * q) hC₁ hU hm hT hkT (by linarith)
  have e : (U / 32) ^ 2 / (2 * (4 * (C₁ * U ^ 2 / m * T))) =
      (U / 8) ^ 2 / (2 * (4 * (C₁ * U ^ 2 / m * T))) / 16 := by ring
  rw [e, le_div_iff₀ (by norm_num)]
  linarith

/-- §14.9, the exponent of the maximal inequality for the global bound at half of the detected value
`A_u²/1600000` and the bracket `4C₁(A_u⁸/K)T`: at least `qm(1 + log A_u)` above a floor. -/
theorem Pair_Exp.pair_run_exponent_global {σ θ μ : ℝ} (E : Pair_Exp σ θ μ) (C₁ T₀ q : ℝ)
    (hC₁ : 0 < C₁) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (A K T : ℝ) (m : ℕ), B₀ ≤ A → 0 < K → 0 < T → T ≤ T₀ → m ≤ K / A ^ μ →
      q * m * (1 + Real.log A) ≤ (A ^ 2 / 3200000) ^ 2 / (2 * (4 * (C₁ * A ^ 8 / K * T))) := by
  obtain ⟨B₀, hB₀, h⟩ := E.pair_exponent_global C₁ T₀ (16 * q) hC₁
  refine ⟨B₀, hB₀, fun A K T m hA hK hT hTT hm => ?_⟩
  have h1 := h A K T m hA hK hT hTT hm
  have e : (A ^ 2 / 3200000) ^ 2 / (2 * (4 * (C₁ * A ^ 8 / K * T))) =
      (A ^ 2 / 800000) ^ 2 / (2 * (4 * (C₁ * A ^ 8 / K * T))) / 16 := by ring
  rw [e, le_div_iff₀ (by norm_num)]
  linarith

end Contact

end Anderson2D.Stage
