module

public import AndersonEdge.Stage.RowTests
public import Anderson2D.PathWarm.TwRowFourth
public import Anderson2D.Stage.BaseExpand

/-!
# The fourth moment of the columns along the warm stage (§17.4)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm
open scoped Topology

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-- `‖x‖_{p,c} ≥ 0`. -/
private theorem rowFourth_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The Euclidean norm: `‖x‖_{2,c} = (Σ|x|²)^{1/2}`. -/
private theorem rowFourth_wNorm_two (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  norm_num

/-- Minkowski's inequality for `p ≥ 1`. -/
private theorem rowFourth_wNorm_add {p : ℝ} (hp : 1 ≤ p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (u v : Site l → ℂ) : wNorm p c (u + v) ≤ wNorm p c u + wNorm p c v := by
  simpa only [Pi.add_def] using Anderson2D.Probe.detect_wNorm_add p hp c hc u v

/-- Comparison of two counting-vector norms from a pointwise bound of the terms. -/
private theorem rowFourth_wNorm_cmp {p : ℝ} (hp : 0 < p) {c c' : Site l → ℝ} {k : ℝ} (hk : 0 ≤ k)
    {u v : Site l → ℂ}
    (h : ∀ a, c' a ^ (1 - p / 2) * ‖v a‖ ^ p ≤ k ^ p * (c a ^ (1 - p / 2) * ‖u a‖ ^ p))
    (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a) :
    wNorm p c' v ≤ k * wNorm p c u := by
  unfold wNorm
  have hS : 0 ≤ ∑ a, c a ^ (1 - p / 2) * ‖u a‖ ^ p :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hS' : 0 ≤ ∑ a, c' a ^ (1 - p / 2) * ‖v a‖ ^ p :=
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hc' a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc (∑ a, c' a ^ (1 - p / 2) * ‖v a‖ ^ p) ^ (1 / p)
      ≤ (k ^ p * ∑ a, c a ^ (1 - p / 2) * ‖u a‖ ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow hS' ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => h a
    _ = k * (∑ a, c a ^ (1 - p / 2) * ‖u a‖ ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hk _) hS, ← Real.rpow_mul hk,
          mul_one_div_cancel hp.ne', Real.rpow_one]

/-- `∂^n(cf) = c∂^nf` for a nonzero complex constant `c`. -/
private theorem rowFourth_iter_mul {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (c : ℂ) (hc : c ≠ 0) (f : E' → ℂ) (n : ℕ) (x : E') (v : Fin n → E') :
    iteratedFDeriv ℝ n (fun y => c * f y) x v = c * iteratedFDeriv ℝ n f x v := by
  have h := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
    (Units.mk0 c hc)).iteratedFDeriv_comp_left (f := f) (x := x) (i := n)
  have e : (⇑(ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) (Units.mk0 c hc)) ∘ f) =
      fun y => c * f y := by
    funext y
    simp [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def]
  rw [e] at h
  rw [h]
  simp [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def]

/-- `∂(cf) = c∂f` for a complex constant `c`. -/
private theorem rowFourth_fd_mul {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (c : ℂ) (f : E' → ℂ) (x v : E') :
    fderiv ℝ (fun y => c * f y) x v = c * fderiv ℝ f x v := by
  have e : (fun y => c * f y) = c • f := by
    funext y
    simp
  rw [e, fderiv_const_smul_field]
  simp

/-- The generator is linear in a nonzero constant factor: `𝓛(cF) = c𝓛F`. -/
private theorem rowFourth_gen_mul (γ : ℝ) (c : ℂ) (hc : c ≠ 0)
    (F : (Site l → ℝ) × ℝ → ℂ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun q => c * F q) p = c * gen γ F p := by
  unfold gen
  rw [deriv_const_mul_field]
  simp only [rowFourth_iter_mul c hc (fun Z => F (Z, p.2)), ← Finset.mul_sum]
  ring

/-- Division of a bounded difference by `B > 0`. -/
private theorem rowFourth_abs_div {w1 w0 τ G P Q B ε : ℝ} (hB : 0 < B)
    (h : |w1 - w0 - τ * G - P - Q| ≤ ε) :
    |w1 / B - w0 / B - τ * (G / B) - B⁻¹ * P - B⁻¹ * Q| ≤ ε / B := by
  have e : w1 / B - w0 / B - τ * (G / B) - B⁻¹ * P - B⁻¹ * Q = (w1 - w0 - τ * G - P - Q) / B := by
    field_simp
  rw [e, abs_div, abs_of_pos hB]
  exact div_le_div_of_nonneg_right h hB.le

/-- One node of the barrier: `w₁/B₀ = X + τD + P + e` with `D ≤ c₁ − (115/121)X` and
`B₀ ≤ e^{τ/4}B₁` give
`w₁/B₁ ≤ X + τ(c₁ + τ/16 + (τc₁ + s)/2 − (7/10)X) + P + e`. -/
private theorem rowFourth_arith {X τ D P e c₁ s B0 B1 w1 : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 100)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hw1 : 0 ≤ w1) (hB0 : 0 < B0) (hB1 : 0 < B1)
    (hB : B0 ≤ Real.exp (τ / 4) * B1) (heq : w1 / B0 = X + τ * D + P + e)
    (hD : D ≤ c₁ - 115 / 121 * X) (hc₁ : 0 ≤ c₁) (hPe : P + e ≤ s) (hs0 : 0 ≤ s) :
    w1 / B1 ≤ X + τ * (c₁ + τ / 16 + (τ * c₁ + s) / 2 - 7 / 10 * X) + P + e := by
  have hY0 : 0 ≤ w1 / B0 := div_nonneg hw1 hB0.le
  have hexp : Real.exp (τ / 4) ≤ 1 + τ / 4 + (τ / 4) ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := τ / 4) (by rw [abs_le]; constructor <;> linarith)
    linarith [(abs_le.1 h).2]
  have h1 : w1 / B1 ≤ w1 / B0 * Real.exp (τ / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hB0, div_mul_eq_mul_div, div_le_iff₀ hB1]
    calc w1 * B0 ≤ w1 * (Real.exp (τ / 4) * B1) := mul_le_mul_of_nonneg_left hB hw1
      _ = w1 * Real.exp (τ / 4) * B1 := by ring
  have hY : w1 / B0 ≤ X + τ * c₁ + s := by
    have : τ * D ≤ τ * c₁ := by
      have := mul_le_mul_of_nonneg_left hD hτ0
      nlinarith
    linarith
  have h2 : w1 / B0 * Real.exp (τ / 4) ≤ w1 / B0 * (1 + τ / 4 + (τ / 4) ^ 2) :=
    mul_le_mul_of_nonneg_left hexp hY0
  have h3 : w1 / B0 * (τ / 4 + (τ / 4) ^ 2) ≤ (X + τ * c₁ + s) * (τ / 4 + (τ / 4) ^ 2) :=
    mul_le_mul_of_nonneg_right hY (by positivity)
  have h4 : X * (τ / 4 + (τ / 4) ^ 2) ≤ τ / 4 * X + τ * (τ / 16) := by
    have : X * (τ / 4) ^ 2 ≤ 1 * (τ / 4) ^ 2 := mul_le_mul_of_nonneg_right hX1 (sq_nonneg _)
    nlinarith
  have hs : 0 ≤ τ * c₁ + s := by positivity
  have h5 : (τ * c₁ + s) * (τ / 4 + (τ / 4) ^ 2) ≤ τ * ((τ * c₁ + s) / 2) := by
    have : τ / 4 + (τ / 4) ^ 2 ≤ τ / 2 := by nlinarith
    nlinarith
  have h6 : τ * D ≤ τ * (c₁ - 115 / 121 * X) := mul_le_mul_of_nonneg_left hD hτ0
  have h7 : τ * (c₁ - 115 / 121 * X) + τ / 4 * X ≤ τ * (c₁ - 7 / 10 * X) := by nlinarith
  nlinarith

/-- The discrete barrier along the nodes `i₀ ≤ i ≤ K`: if every window `s ≤ e` satisfies
`X_e ≤ X_s + ∑_{s ≤ i < e} τ_i(c − aX_i) + η` with `a > 0`, `X ≥ 0`, `τ ≥ 0` and
`τ_i c ≤ δ` with `δ ≥ 0`, then `X_e ≤ max(X_{i₀}, c/a) + δ + η` at every node. -/
private theorem rowFourth_barrier {i₀ K : ℕ} {X τ : ℕ → ℝ} {a c δ η : ℝ} (ha : 0 < a)
    (hX : ∀ i, 0 ≤ X i) (hτ : ∀ i, 0 ≤ τ i) (hδ0 : 0 ≤ δ)
    (hδ : ∀ i, i₀ ≤ i → i < K → τ i * c ≤ δ)
    (hwin : ∀ s e, i₀ ≤ s → s ≤ e → e ≤ K →
      X e ≤ X s + (∑ i ∈ Finset.Ico s e, τ i * (c - a * X i)) + η) :
    ∀ e, i₀ ≤ e → e ≤ K → X e ≤ max (X i₀) (c / a) + δ + η := by
  intro e he heK
  set M := max (X i₀) (c / a) with hM
  have hη : 0 ≤ η := by
    have := hwin e e he le_rfl heK
    simpa using this
  set s := Nat.findGreatest (fun i => i₀ ≤ i ∧ X i ≤ M) e with hs
  have hs0 : i₀ ≤ s ∧ X s ≤ M :=
    Nat.findGreatest_spec (P := fun i => i₀ ≤ i ∧ X i ≤ M) he ⟨le_rfl, le_max_left _ _⟩
  have hse : s ≤ e := Nat.findGreatest_le e
  have hgt : ∀ i, s < i → i ≤ e → M < X i := by
    intro i hsi hie
    by_contra hle
    have := Nat.le_findGreatest (P := fun i => i₀ ≤ i ∧ X i ≤ M) hie
      ⟨hs0.1.trans hsi.le, not_lt.1 hle⟩
    omega
  have hw := hwin s e hs0.1 hse heK
  rcases Nat.eq_or_lt_of_le hse with hse' | hse'
  · rw [← hse']
    linarith
  · have hsplit : ∑ i ∈ Finset.Ico s e, τ i * (c - a * X i) =
        τ s * (c - a * X s) + ∑ i ∈ Finset.Ico (s + 1) e, τ i * (c - a * X i) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hse']
    have h1 : τ s * (c - a * X s) ≤ δ := by
      have := mul_nonneg (hτ s) (mul_nonneg ha.le (hX s))
      nlinarith [hδ s hs0.1 (by omega)]
    have h2 : ∑ i ∈ Finset.Ico (s + 1) e, τ i * (c - a * X i) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have hXi := hgt i (by omega) hi2.le
      have hca : c ≤ a * X i := by
        have h3 : c / a ≤ M := le_max_right _ _
        have h4 := (div_le_iff₀ ha).1 (h3.trans hXi.le)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (hτ i) (by linarith)
    have := hs0.2
    linarith

/-- `((1 + T)α + η)⁴ ≤ α⁴ + 4(T + η)(1 + T + η)³` for `0 ≤ α ≤ 1`. -/
private theorem rowFourth_pow4 {α T η : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    (hη : 0 ≤ η) :
    ((1 + T) * α + η) ^ 4 ≤ α ^ 4 + 4 * (T + η) * (1 + T + η) ^ 3 := by
  set u := (1 + T) * α + η with hu
  have hua : α ≤ u := by nlinarith
  have hu1 : u ≤ 1 + T + η := by nlinarith
  have hu0 : 0 ≤ u := by positivity
  have hd : u - α ≤ T + η := by nlinarith
  have e : u ^ 4 - α ^ 4 = (u - α) * (u ^ 3 + u ^ 2 * α + u * α ^ 2 + α ^ 3) := by ring
  have hs : u ^ 3 + u ^ 2 * α + u * α ^ 2 + α ^ 3 ≤ 4 * (1 + T + η) ^ 3 := by
    have h1 : u ^ 2 * α ≤ u ^ 3 := by
      have := mul_le_mul_of_nonneg_left hua (sq_nonneg u)
      nlinarith
    have h2 : u * α ^ 2 ≤ u ^ 3 := by
      have := mul_le_mul hua hua hα0 hu0
      nlinarith
    have h3 : α ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hα0 hua 3
    have h4 : u ^ 3 ≤ (1 + T + η) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
    linarith
  have hs0 : 0 ≤ u ^ 3 + u ^ 2 * α + u * α ^ 2 + α ^ 3 := by positivity
  have h5 : (u - α) * (u ^ 3 + u ^ 2 * α + u * α ^ 2 + α ^ 3) ≤ (T + η) * (4 * (1 + T + η) ^ 3) :=
    mul_le_mul hd hs hs0 (by positivity)
  linarith

/-- The column moment across a jump: if the two states have the same `h`, the field moves
by `|ν⁺ − ν| ≤ |y|T` with `T ≤ 1/2`, and the column moves by `‖Y⁺_x − Y_x‖_{4,c⁺} ≤ q` with
`q⁴ ≤ η⁴B`, then `‖Y⁺_x‖⁴_{4,c⁺}/B ≤ ‖Y_x‖⁴_{4,c}/B + 4(T + η)(1 + T + η)³` whenever
`‖Y_x‖⁴_{4,c} ≤ B`. -/
private theorem rowFourth_join_data (d d' : RespData l) (hc : ∀ a, 0 < d.mass a)
    (hc' : ∀ a, 0 < d'.mass a) (hh : d'.h = d.h) {T η B q : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / 2) (hη0 : 0 ≤ η) (hB : 0 < B)
    (hν : ∀ a, ‖d'.ν a - d.ν a‖ ≤ |d.y a| * T) (x : Site l)
    (hcol : wNorm 4 d'.mass (Stage.colY d' x - Stage.colY d x) ≤ q) (hq : q ^ 4 ≤ η ^ 4 * B)
    (hX : wNorm 4 d.mass (Stage.colY d x) ^ 4 ≤ B) :
    wNorm 4 d'.mass (Stage.colY d' x) ^ 4 / B ≤
      wNorm 4 d.mass (Stage.colY d x) ^ 4 / B + 4 * (T + η) * (1 + T + η) ^ 3 := by
  set a := wNorm 4 d.mass (Stage.colY d x) with ha
  have ha0 : 0 ≤ a := rowFourth_wNorm_nonneg 4 hc _
  -- the masses move by at most the factor `(1 − T)²`
  have hmass : ∀ z, (1 - T) ^ 2 * d.mass z ≤ d'.mass z := by
    intro z
    have hy : |d'.y z - d.y z| ≤ |d.y z| * T := by
      have := Complex.abs_im_le_norm (d'.ν z - d.ν z)
      rw [Complex.sub_im] at this
      exact this.trans (hν z)
    have hy' : |d.y z| * (1 - T) ≤ |d'.y z| := by
      have := abs_sub_abs_le_abs_sub (d.y z) (d'.y z)
      rw [abs_sub_comm] at this
      nlinarith [abs_nonneg (d.y z)]
    have hsq : (d.y z) ^ 2 * (1 - T) ^ 2 ≤ (d'.y z) ^ 2 := by
      have h1 : 0 ≤ |d.y z| * (1 - T) := mul_nonneg (abs_nonneg _) (by linarith)
      have := pow_le_pow_left₀ h1 hy' 2
      rw [mul_pow, sq_abs, sq_abs] at this
      exact this
    have hmz : d'.mass z = d.h * (d'.y z) ^ 2 := by
      simp only [RespData.mass, hh]
    have hh0 : 0 ≤ d.h := by
      have h1 := hc z
      simp only [RespData.mass] at h1
      by_contra hneg
      have hneg : d.h < 0 := not_le.1 hneg
      have := mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg (d.y z))
      linarith
    rw [hmz]
    simp only [RespData.mass]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh0]
  have hkey : (1 : ℝ) ≤ (1 + T) ^ 4 * (1 - T) ^ 2 := by
    have h0 : 0 ≤ 1 - T - T ^ 2 := by nlinarith
    have h1 : 1 ≤ (1 + T) ^ 2 * (1 - T) := by nlinarith [mul_nonneg hT0 h0]
    have h2 : (1 + T) ^ 4 * (1 - T) ^ 2 = ((1 + T) ^ 2 * (1 - T)) ^ 2 := by ring
    rw [h2]
    nlinarith
  have h1 : wNorm 4 d'.mass (Stage.colY d x) ≤ (1 + T) * a := by
    refine rowFourth_wNorm_cmp (by norm_num) (by linarith) (fun z => ?_) hc hc'
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    have e4 : ∀ y : ℝ, y ^ (4 : ℝ) = y ^ (4 : ℕ) := fun y => by
      exact_mod_cast Real.rpow_natCast y 4
    simp only [e4]
    have hcz := hc z
    have hcz' := hc' z
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) 4)
    rw [inv_le_iff_one_le_mul₀ hcz', mul_assoc, mul_comm (d.mass z)⁻¹, ← mul_assoc,
      ← div_eq_mul_inv, le_div_iff₀ hcz, one_mul]
    have h3 := hmass z
    have e1 := mul_le_mul_of_nonneg_right hkey hcz.le
    have e2 := mul_le_mul_of_nonneg_left h3 (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + T) 4)
    nlinarith
  have h2 : wNorm 4 d'.mass (Stage.colY d' x) ≤ (1 + T) * a + q := by
    have e : Stage.colY d' x =
        fun z => Stage.colY d x z + (Stage.colY d' x - Stage.colY d x) z := by
      funext z
      simp
    rw [e]
    refine (Anderson2D.Probe.detect_wNorm_add 4 (by norm_num) d'.mass hc' _ _).trans ?_
    exact add_le_add h1 hcol
  set b := B ^ (1 / 4 : ℝ) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hB _
  have hb4 : b ^ 4 = B := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hB.le]
    norm_num
  have hq0 : 0 ≤ q := (rowFourth_wNorm_nonneg 4 hc' _).trans hcol
  have hqb : q ≤ η * b := by
    refine (pow_le_pow_iff_left₀ hq0 (mul_nonneg hη0 hb0.le) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, hb4]
    exact hq
  have hab : a ≤ b := by
    refine (pow_le_pow_iff_left₀ ha0 hb0.le (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [hb4]
    exact hX
  set α := a / b with hα
  have hα0 : 0 ≤ α := div_nonneg ha0 hb0.le
  have hα1 : α ≤ 1 := (div_le_one hb0).2 hab
  have hw0 := rowFourth_wNorm_nonneg 4 hc' (Stage.colY d' x)
  have h3 : wNorm 4 d'.mass (Stage.colY d' x) / b ≤ (1 + T) * α + η := by
    rw [div_le_iff₀ hb0, add_mul, mul_assoc, hα, div_mul_cancel₀ _ hb0.ne']
    linarith
  have h4 := rowFourth_pow4 hα0 hα1 hT0 hη0
  have h5 : (wNorm 4 d'.mass (Stage.colY d' x) / b) ^ 4 ≤ ((1 + T) * α + η) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg hw0 hb0.le) h3 4
  have e1 : wNorm 4 d'.mass (Stage.colY d' x) ^ 4 / B =
      (wNorm 4 d'.mass (Stage.colY d' x) / b) ^ 4 := by rw [div_pow, hb4]
  have e2 : a ^ 4 / B = α ^ 4 := by rw [hα, div_pow, hb4]
  rw [e1, e2]
  linarith

end

section

variable {l : ℕ} [NeZero l]
variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}

/-- The base data of a branch and its data at the mass scale `N = (γY)⁻¹` have the same `𝔪`,
masses, response matrix and `𝒬`. -/
private theorem rowFourth_data {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ) :
    (Anderson2D.Stage.baseData H0 E γ Y q (ν q)).m = (branchData' H0 (1 / (γ * Y)) E γ ν q).m ∧
    (∀ a, (Anderson2D.Stage.baseData H0 E γ Y q (ν q)).mass a =
      (branchData' H0 (1 / (γ * Y)) E γ ν q).mass a) ∧
    (Anderson2D.Stage.baseData H0 E γ Y q (ν q)).C = (branchData' H0 (1 / (γ * Y)) E γ ν q).C ∧
    (Anderson2D.Stage.baseData H0 E γ Y q (ν q)).Qd =
      (branchData' H0 (1 / (γ * Y)) E γ ν q).Qd := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  refine ⟨by simp only [Anderson2D.Stage.baseData, branchData'], fun a => ?_, ?_, ?_⟩
  · rw [TwRowFourth_mass hγ hY]
    simp only [RespData.mass, RespData.h, RespData.y, branchData']
    field_simp
  · ext a b
    have hs : (Real.sqrt Y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hY).ne'
    have hss : (Real.sqrt Y : ℂ) * (Real.sqrt Y : ℂ) = (Y : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hY.le
    simp only [RespData.C, RespData.y, Anderson2D.Stage.baseData, branchData', Matrix.of_apply,
      Matrix.smul_apply,
      smul_eq_mul, Complex.div_ofReal_im, Real.sqrt_div' _ hY.le]
    push_cast
    field_simp
    rw [sq (Real.sqrt Y : ℂ), hss]
    ring
  · ext a b
    simp only [RespData.Qd, RespData.y, Anderson2D.Stage.baseData, branchData', Matrix.of_apply,
      Matrix.smul_apply,
      smul_eq_mul, Complex.div_ofReal_im]
    rw [div_div_div_cancel_right₀ hY.ne']
    push_cast
    field_simp

omit [NeZero l] in
/-- `H₀ + diag Z` is Hermitian for a real symmetric `H₀`. -/
private theorem rowFourth_herm {H0 : Matrix (Site l) (Site l) ℂ} (hRS : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hRS.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- `H₀ + diag Z` has real entries for a real symmetric `H₀`. -/
private theorem rowFourth_real {H0 : Matrix (Site l) (Site l) ℂ} (hRS : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im, hRS.2, zero_add]
  by_cases hxz : x = z
  · subst hxz
    rw [diagonal_apply_eq, Complex.ofReal_im]
  · rw [diagonal_apply_ne _ hxz, Complex.zero_im]

/-- The bound `E_b ≤ C_E(1 + log M)(J₀/𝔪)^{1/3}` of the column error at a positive root with
`‖𝒮‖ ≤ C₀`, an analytic gap and `J₀ ≤ T`. -/
private theorem rowFourth_colE (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ CE : ℝ, 1 ≤ CE ∧ ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E M T q : ℝ)
      (d : RespData l), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → 0 < d.m → 1 < M →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ → InvBound d C₀ →
      PolySize d M a → 0 ≤ q → q < 1 → AnalyticGap (analyticQ d.G d.β) q → 0 < T →
      d.J 0 ≤ T → ∀ x, colE d 2 (fun _ => 1) x T ≤
        CE * (1 + Real.log M) * (d.J 0 / d.m) ^ (1 / 3 : ℝ) := by
  obtain ⟨_Cm, -, hmix⟩ := cl_mixed
  obtain ⟨Cw, hCw, hwi⟩ := warm_inverse C₀ a hC₀ ha
  have hsC := Real.sqrt_nonneg Cw
  refine ⟨2 * (2 * Cw + Real.sqrt Cw) + 1, by linarith, ?_⟩
  intro l _ H E M T q d hH hHr hβ hm hM hν hG hIB hPS hq0 hq1 hgap hT hJT x
  obtain ⟨hsym, -, -, -, -, hmk, hmass, -, -, -⟩ :=
    resp_markov hH hHr d hm hβ hν hG (q := q) ⟨hq0, hq1⟩ hgap
  have hc : ∀ a, 0 < d.mass a := fun a => (hmass a).1
  have hCsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    have := congrFun (congrFun hsym a) b
    rwa [transpose_apply] at this
  obtain ⟨hu, -, -, -, -, hv, hB⟩ := hwi l H E M d hH hHr hβ hm hM hν hG hIB hPS
  have h4 := (hmix l H E d hH hHr hβ hm hν hG).1
  set ε := d.J 0 / d.m with hεdef
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (by simp)) (sq_nonneg _)
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM.le
  set z := colZ d x with hzdef
  -- the Euclidean norm of the column
  have hrow : ∀ y, ∑ b, ‖d.C y b‖ ^ 2 = d.m * d.mass y := by
    intro y
    have h1 := hmk y
    have e : ∀ b, d.mass b * d.D y b = ‖d.C y b‖ ^ 2 / (d.m * d.mass y) := by
      intro b
      have := hc b
      have := hc y
      simp only [RespData.D]
      field_simp
    simp only [e, ← Finset.sum_div] at h1
    have hpos : 0 < d.m * d.mass y := mul_pos hm (hc y)
    rw [div_eq_one_iff_eq hpos.ne'] at h1
    exact h1
  have hcol : ∀ y, ∑ b, ‖d.C b y‖ ^ 2 = d.m * d.mass y := fun y => by
    rw [← hrow y]
    exact Finset.sum_congr rfl fun b _ => by rw [hCsym]
  have hz : ∑ y, ‖z y‖ ^ 2 = 1 := by
    have hpos : 0 < d.m * d.mass x := mul_pos hm (hc x)
    have e : ∀ y, ‖z y‖ ^ 2 = ‖d.C y x‖ ^ 2 / (d.m * d.mass x) := fun y => by
      simp only [hzdef, colZ, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hpos.le]
    simp only [e, ← Finset.sum_div, hcol x]
    exact div_self hpos.ne'
  -- `‖Cw‖_{4,c} ≤ κ‖w‖₂`
  set κ : ℝ := (2 * d.m * ε ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) with hκdef
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (by positivity) _
  have hκ4 : κ ^ 4 = 2 * d.m * ε ^ (1 / 3 : ℝ) := by
    rw [hκdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hC4 : ∀ w : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ w) ≤
      κ * Real.sqrt (∑ y, ‖w y‖ ^ 2) := by
    intro w
    have h1 := h4 w
    rw [rowFourth_wNorm_two] at h1
    have h0 := rowFourth_wNorm_nonneg 4 hc (d.C *ᵥ w)
    refine (pow_le_pow_iff_left₀ h0 (mul_nonneg hκ0 (Real.sqrt_nonneg _))
      (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, hκ4]
    exact h1
  -- the field part
  have hVz : Real.sqrt (∑ y, ‖(d.Vc *ᵥ z) y‖ ^ 2) ≤
      2 * Cw * (1 + Real.log M) * Real.sqrt ε := by
    have e : d.Vc *ᵥ z = (fun y => d.v y * z y) + (d.B *ᵥ z) := by
      funext y
      simp [RespData.Vc, add_mulVec, mulVec_diagonal]
    rw [e, ← rowFourth_wNorm_two d.mass]
    refine (rowFourth_wNorm_add (le_refl 2 |>.trans' (by norm_num)) hc _ _).trans ?_
    have h1 : wNorm 2 d.mass (fun y => d.v y * z y) ≤ Cw * (1 + Real.log M) * Real.sqrt ε := by
      rw [rowFourth_wNorm_two]
      have h2 : ∑ y, ‖d.v y * z y‖ ^ 2 ≤
          (Cw * (1 + Real.log M) * Real.sqrt ε) ^ 2 * ∑ y, ‖z y‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv y) 2)
          (sq_nonneg _)
      rw [hz, mul_one] at h2
      refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
      exact Real.sqrt_sq (by positivity)
    have h3 : wNorm 2 d.mass (d.B *ᵥ z) ≤ Cw * Real.sqrt ε := by
      have h5 := hB (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl (by norm_num)
        (fun y => by simp [hcol y]) (fun y => by simp [hcol y]) z
      simp only [Complex.ofReal_one, one_mul, div_one] at h5
      refine h5.trans (le_of_eq ?_)
      rw [rowFourth_wNorm_two, hz, Real.sqrt_one]
      ring
    have h6 : Cw * Real.sqrt ε ≤ Cw * (1 + Real.log M) * Real.sqrt ε := by
      have := mul_nonneg (mul_nonneg hCw.le (Real.sqrt_nonneg ε)) hlogM
      nlinarith
    linarith
  -- the noise part
  have hUz : ∑ j, ∑ y, ‖d.u j y * z y‖ ^ 2 ≤ Cw * ε := by
    rw [Finset.sum_comm]
    calc ∑ y, ∑ j, ‖d.u j y * z y‖ ^ 2 = ∑ y, ‖z y‖ ^ 2 * ∑ j, ‖d.u j y‖ ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow, mul_comm]
      _ ≤ ∑ y, ‖z y‖ ^ 2 * (Cw * ε) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (sq_nonneg _)
      _ = Cw * ε := by rw [← Finset.sum_mul, hz, one_mul]
  have hU4 : Real.sqrt (∑ j, wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2) ≤
      κ * Real.sqrt Cw * Real.sqrt ε := by
    have h1 : ∑ j, wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2 ≤
        κ ^ 2 * (Cw * ε) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hUz (sq_nonneg κ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 := hC4 (fun y => d.u j y * z y)
      have h3 := rowFourth_wNorm_nonneg 4 hc (d.C *ᵥ fun y => d.u j y * z y)
      calc wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2 ≤
          (κ * Real.sqrt (∑ y, ‖d.u j y * z y‖ ^ 2)) ^ 2 := pow_le_pow_left₀ h3 h2 2
        _ = κ ^ 2 * ∑ y, ‖d.u j y * z y‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _)]
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ0, Real.sqrt_mul hCw.le, mul_assoc]
  -- the power of `T`
  have hkey : T ^ (-(1 / 4 : ℝ)) * κ * Real.sqrt ε ≤ 2 * ε ^ (1 / 3 : ℝ) := by
    have hT4 : (T ^ (-(1 / 4 : ℝ))) ^ 4 = T⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
      norm_num
      exact Real.rpow_neg_one T
    have hs4 : (Real.sqrt ε) ^ 4 = ε ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hε0]
    have he3 : (ε ^ (1 / 3 : ℝ)) ^ 3 = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0]
      norm_num
    have hmε : d.m * ε ≤ T := by
      rw [hεdef, mul_div_cancel₀ _ hm.ne']
      exact hJT
    have hA0 : 0 ≤ T ^ (-(1 / 4 : ℝ)) * κ * Real.sqrt ε :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hT.le _) hκ0) (Real.sqrt_nonneg _)
    have he0 : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε0 _
    refine (pow_le_pow_iff_left₀ hA0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, mul_pow, hT4, hκ4, hs4, mul_pow]
    set u := ε ^ (1 / 3 : ℝ) with hu
    have hε : ε = u ^ 3 := he3.symm
    have h1 : d.m * u ^ 3 / T ≤ 1 := by
      rw [div_le_one hT, ← hε]
      exact hmε
    have h2 : T⁻¹ * (2 * d.m * u) * ε ^ 2 = 2 * u ^ 4 * (d.m * u ^ 3 / T) := by
      rw [hε]
      field_simp
    rw [h2]
    have hu4 : 0 ≤ u ^ 4 := by positivity
    nlinarith
  -- assembly
  unfold colE
  simp only [Complex.ofReal_one, one_mul]
  rw [show (2 * ((2 : ℕ) : ℝ)) = 4 by norm_num, show (-(1 / (4 : ℝ))) = -(1 / 4 : ℝ) by norm_num]
  have hTp := Real.rpow_nonneg hT.le (-(1 / 4 : ℝ))
  have hV := hC4 (d.Vc *ᵥ z)
  have hsum : wNorm 4 d.mass (d.C *ᵥ (d.Vc *ᵥ z)) +
      Real.sqrt (∑ j, wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2) ≤
      κ * Real.sqrt ε * (2 * Cw + Real.sqrt Cw) * (1 + Real.log M) := by
    have h1 := mul_le_mul_of_nonneg_left hVz hκ0
    have h2 : κ * Real.sqrt Cw * Real.sqrt ε ≤
        κ * Real.sqrt ε * Real.sqrt Cw * (1 + Real.log M) := by
      have := mul_nonneg (mul_nonneg hκ0 (Real.sqrt_nonneg ε)) hsC
      nlinarith
    nlinarith
  calc T ^ (-(1 / 4 : ℝ)) * (wNorm 4 d.mass (d.C *ᵥ (d.Vc *ᵥ z)) +
        Real.sqrt (∑ j, wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2))
      ≤ T ^ (-(1 / 4 : ℝ)) * (κ * Real.sqrt ε * (2 * Cw + Real.sqrt Cw) * (1 + Real.log M)) :=
        mul_le_mul_of_nonneg_left hsum hTp
    _ = (T ^ (-(1 / 4 : ℝ)) * κ * Real.sqrt ε) * (2 * Cw + Real.sqrt Cw) *
          (1 + Real.log M) := by ring
    _ ≤ (2 * ε ^ (1 / 3 : ℝ)) * (2 * Cw + Real.sqrt Cw) * (1 + Real.log M) := by
        gcongr
    _ ≤ (2 * (2 * Cw + Real.sqrt Cw) + 1) * (1 + Real.log M) * ε ^ (1 / 3 : ℝ) := by
        have := Real.rpow_nonneg hε0 (1 / 3 : ℝ)
        nlinarith

/-- The drift of the column moment `X_x = ‖Y_x‖⁴_{4,c}/B` at a point of a branch of positive
roots: the drift of the column at `q = 2`, `b = 1` and `T = B`, the bound of the term `𝓘` with
`θ = 1/121` and the bound on `E_b`. -/
private theorem rowFourth_drift (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (N E γ M B q CP ϵ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ) (x : Site l),
      RealSym H0 → 0 < γ → 0 < N → 1 < M → IsBranch' H0 E γ ν U → p ∈ U →
      InvBound (branchData' H0 N E γ ν p) C₀ → PolySize (branchData' H0 N E γ ν p) M a →
      0 ≤ q → q < 1 → AnalyticGap (analyticQ (branchData' H0 N E γ ν p).G
        (branchData' H0 N E γ ν p).β) q →
      0 < B → (branchData' H0 N E γ ν p).J 0 ≤ B → B ≤ N → 0 ≤ ϵ → ϵ ≤ 1 / 242 →
      242 * CP ^ 2 ≤ B →
      (∀ f : Site l → ℝ, fieldNorm 2 (branchData' H0 N E γ ν p).mass
        (pKer (branchData' H0 N E γ ν p) *ᵥ f) ≤
          CP * fieldNorm 1 (branchData' H0 N E γ ν p).mass f +
            ϵ * fieldNorm 2 (branchData' H0 N E γ ν p).mass f) →
      (gen γ (fun p' => ((Warm.colY (branchData' H0 N E γ ν p') 2 (fun _ => 1) x / B : ℝ) : ℂ))
        p).re ≤
        -(115 / 121) * (Warm.colY (branchData' H0 N E γ ν p) 2 (fun _ => 1) x / B) +
          363 * CP ^ 2 / B +
          K₂ * (1 + Real.log M) ^ 2 * ((branchData' H0 N E γ ν p).J 0 / N) ^ (1 / 3 : ℝ) := by
  obtain ⟨Cst, hCst, hbc⟩ := base_column C₀ a 2 2 (Or.inr rfl) hC₀ ha
  obtain ⟨CE, hCE, hcE⟩ := rowFourth_colE C₀ a hC₀ ha
  refine ⟨Cst * (CE + CE ^ 2 + 1), by positivity, ?_⟩
  intro l _ H0 N E γ M B q CP ϵ ν U p x hRS hγ hN hM hbr hp hIB hPS hq0 hq1 hgap hB hJB hBN
    hϵ0 hϵ hCPB hsm
  set d := branchData' H0 N E γ ν p with hd
  have hβ : 0 < d.β := by
    simp only [hd, branchData']
    exact mul_pos hγ (Real.exp_pos _)
  have hdm : d.m = N := by simp only [hd, branchData']
  have hm : 0 < d.m := by rw [hdm]; exact hN
  have hroot : IsPositiveRoot (respHam' H0 p.1) E d.β d.ν := by
    simp only [hd, branchData']
    exact hbr.2.2 p hp
  have hherm := rowFourth_herm hRS p.1
  have hreal := rowFourth_real hRS p.1
  have hG : d.G = (fieldPencil (respHam' H0 p.1) E d.β d.ν)⁻¹ := by simp only [hd, branchData']
  obtain ⟨hsym, -, -, -, -, hmk, hmass, -, -, -⟩ :=
    resp_markov hherm hreal d hm hβ hroot hG (q := q) ⟨hq0, hq1⟩ hgap
  have hc : ∀ a, 0 < d.mass a := fun a => (hmass a).1
  have hCsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    have := congrFun (congrFun hsym a) b
    rwa [transpose_apply] at this
  have hDsym : ∀ a b, d.D b a = d.D a b := fun a b => by
    simp only [RespData.D, hCsym a b]
    ring
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b => by
    have := hc a
    have := hc b
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hzsq : ∀ y, ‖colZ d x y‖ ^ 2 = d.mass y * d.D x y := by
    intro y
    have hcx := hc x
    have hcy := hc y
    simp only [colZ, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (mul_nonneg hm.le hcx.le), RespData.D, hCsym x y]
    field_simp
  have hcol : Warm.colY d 2 (fun _ => 1) x = ∑ y, d.mass y * d.D x y ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcy := hc y
    rw [one_pow, mul_one, show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
      pow_mul, hzsq y]
    field_simp
  have hJrow : ∑ y, d.mass y * d.D x y ^ 2 ≤ d.J 0 := by
    have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    simpa only [RespData.J, mul_zero, pow_zero, mul_one] using h
  -- the term `𝓘`
  have hθ : ϵ < 1 / 121 := by linarith
  have hI : colI d 2 (fun _ => 1) x ≤
      1 / 121 * Warm.colY d 2 (fun _ => 1) x + 121 / 2 * CP ^ 2 := by
    have e : colI d 2 (fun _ => 1) x =
        ∑ y, d.mass y * d.D x y * ∑ b, d.P y b * d.D x b := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [one_pow, mul_one, Nat.add_one_sub_one, pow_one]
      rw [hDsym x y]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by rw [hDsym x b]
    have h1 := ord_inj d CP ϵ (1 / 121) hc hϵ0 hθ hsm (fun y => d.D x y)
    have h2 : ∑ y, d.mass y * |d.D x y| = 1 := by
      rw [← hmk x]
      exact Finset.sum_congr rfl fun y _ => by rw [abs_of_nonneg (hD0 x y)]
    rw [h2, one_pow, mul_one] at h1
    have h3 : CP ^ 2 / (4 * (1 / 121 - ϵ)) ≤ 121 / 2 * CP ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have := sq_nonneg CP
      nlinarith
    rw [e, hcol]
    linarith
  have hY0 : 0 ≤ Warm.colY d 2 (fun _ => 1) x := by
    rw [hcol]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hc y).le (sq_nonneg _)
  have hYB : Warm.colY d 2 (fun _ => 1) x ≤ B := hcol ▸ hJrow.trans hJB
  have hKT : Warm.colY d 2 (fun _ => 1) x + colI d 2 (fun _ => 1) x ≤ 2 * B := by
    have := sq_nonneg CP
    nlinarith
  have hbase := hbc l H0 N E γ M 0 0 ν U p (fun _ _ => 1) (fun _ => 0) (fun _ => B) x hRS hγ hN
    hM hbr hp hIB hPS (hJB.trans hBN) (fun _ => zero_le_one)
    (fun _ => hasDerivAt_const p.2 ((1 : ℝ) ^ (2 * 2))) (fun _ => by simp) hB
    (hasDerivAt_const p.2 B) hKT
  have hdr := hbase.1
  rw [← hd] at hdr
  -- the errors
  set ε := d.J 0 / d.m with hεdef
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (by simp)) (sq_nonneg _)
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hε1 : ε ≤ 1 := (div_le_one hm).2 (hJB.trans hBN)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM.le
  have hE := hcE l (respHam' H0 p.1) E M B q d hherm hreal hβ hm hM hroot hG hIB hPS hq0 hq1
    hgap hB hJB x
  set e3 := ε ^ (1 / 3 : ℝ) with he3
  have he30 : 0 ≤ e3 := Real.rpow_nonneg hε0 _
  have he31 : e3 ≤ 1 := Real.rpow_le_one hε0 hε1 (by norm_num)
  have hsq : Real.sqrt (d.J 0 / N) ≤ e3 := by
    rw [show d.J 0 / N = ε by rw [hεdef, hdm]]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (by norm_num) (by norm_num)
  have hE0 : 0 ≤ colE d 2 (fun _ => 1) x B := by
    unfold colE
    refine mul_nonneg (Real.rpow_nonneg hB.le _) (add_nonneg ?_ (Real.sqrt_nonneg _))
    exact rowFourth_wNorm_nonneg _ hc _
  set L := 1 + Real.log M with hL
  have hL1 : 1 ≤ L := by linarith
  have hE2 : colE d 2 (fun _ => 1) x B ^ 2 ≤ CE ^ 2 * L ^ 2 * e3 := by
    have h1 : colE d 2 (fun _ => 1) x B ^ 2 ≤ (CE * L * e3) ^ 2 := pow_le_pow_left₀ hE0 hE 2
    have h2 : e3 ^ 2 ≤ e3 := by nlinarith
    calc colE d 2 (fun _ => 1) x B ^ 2 ≤ (CE * L * e3) ^ 2 := h1
      _ = CE ^ 2 * L ^ 2 * e3 ^ 2 := by ring
      _ ≤ CE ^ 2 * L ^ 2 * e3 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hErr : colE d 2 (fun _ => 1) x B + colE d 2 (fun _ => 1) x B ^ 2 +
      (1 + Real.log M) * Real.sqrt (d.J 0 / N) ≤ (CE + CE ^ 2 + 1) * L ^ 2 * e3 := by
    have h1 : CE * L * e3 ≤ CE * L ^ 2 * e3 := by
      have : L ≤ L ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ CE)
      nlinarith
    have h2 : L * Real.sqrt (d.J 0 / N) ≤ L ^ 2 * e3 := by
      have : L ≤ L ^ 2 := by nlinarith
      calc L * Real.sqrt (d.J 0 / N) ≤ L * e3 := mul_le_mul_of_nonneg_left hsq (by linarith)
        _ ≤ L ^ 2 * e3 := mul_le_mul_of_nonneg_right this he30
    have h3 : (1 + Real.log M) * Real.sqrt (d.J 0 / N) ≤ L ^ 2 * e3 := h2
    linarith
  have hI' : 6 * colI d 2 (fun _ => 1) x / B ≤
      6 / 121 * (Warm.colY d 2 (fun _ => 1) x / B) + 363 * CP ^ 2 / B := by
    have h1 : 6 * colI d 2 (fun _ => 1) x ≤
        6 / 121 * Warm.colY d 2 (fun _ => 1) x + 363 * CP ^ 2 := by linarith
    calc 6 * colI d 2 (fun _ => 1) x / B ≤
        (6 / 121 * Warm.colY d 2 (fun _ => 1) x + 363 * CP ^ 2) / B :=
          div_le_div_of_nonneg_right h1 hB.le
      _ = _ := by ring
  have hdr' : (gen γ (fun p' => ((Warm.colY (branchData' H0 N E γ ν p') 2 (fun _ => 1) x / B :
      ℝ) : ℂ)) p).re ≤ -(Warm.colY d 2 (fun _ => 1) x / B) + 6 * colI d 2 (fun _ => 1) x / B +
        Cst * (colE d 2 (fun _ => 1) x B + colE d 2 (fun _ => 1) x B ^ 2 +
          (1 + Real.log M) * Real.sqrt (d.J 0 / N)) := by
    refine hdr.trans (le_of_eq ?_)
    simp only [zero_div, add_zero, Nat.cast_ofNat]
    ring
  have hC2 := mul_le_mul_of_nonneg_left hErr hCst.le
  have hfin : (d.J 0 / N) ^ (1 / 3 : ℝ) = e3 := by rw [he3, hεdef, hdm]
  rw [hfin]
  calc _ ≤ _ := hdr'
    _ ≤ -(115 / 121) * (Warm.colY d 2 (fun _ => 1) x / B) + 363 * CP ^ 2 / B +
        Cst * ((CE + CE ^ 2 + 1) * L ^ 2 * e3) := by linarith
    _ = _ := by ring

end

section

variable {l : ℕ} [NeZero l]

/-- The constant `C₁` of the expansion of one step (`baseStep_expand`, at every variance and time)
for the powers `𝒬^j1`, `j ≤ J`. -/
def edgeRow_C₁ (J : ℕ) : ℝ := (baseStep_expand (4 / 3) (by norm_num) J).choose

/-- The exponent `A₁` of the expansion of one step (`baseStep_expand`, at every variance and time)
for the powers `𝒬^j1`, `j ≤ J`. -/
def edgeRow_A₁ (J : ℕ) : ℝ := (baseStep_expand (4 / 3) (by norm_num) J).choose_spec.choose

/-- `C₁ ≥ 1` and `A₁ ≥ 0`. -/
theorem edgeRow_CA (J : ℕ) : 1 ≤ edgeRow_C₁ J ∧ 0 ≤ edgeRow_A₁ J := by
  obtain ⟨h1, h2, -⟩ := (baseStep_expand (4 / 3) (by norm_num) J).choose_spec.choose_spec
  exact ⟨h1, h2⟩

/-- The pathwise data of the `ℰ`-process up to the join `j + 1` used by the row lines at the
transition: the facts of the frame, the first join at `s₀ = dExp log 𝔟`, the row tests of the stages
`r ≤ j`, the jumps at the joins `r ≤ j + 1`, and the steps of the good draws. -/
structure TwRowNode_Run (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv C₁ A₁ : ℝ) (B : ℝ → ℝ) (jstar : ℕ)
    (m : ℂ) (g : GridNodes n) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs) (N j : ℕ) : Prop where
  /-- The facts of the frame. -/
  env : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m
  /-- The corrections are symmetric. -/
  symm : ∀ j ω, (ℰ j ω).IsSymm
  /-- The joins increase. -/
  mono : StrictMono k
  /-- The last stage of the prefix is a stage of the division. -/
  jN : j < N
  /-- The last join is a node of the grid. -/
  kN : k N ≤ n
  /-- The first join is at `s₀ = dExp log 𝔟`. -/
  s0 : gridTime g (k 0) = dExp * Real.log 𝔟
  /-- The last join is at `60 log 𝔪`. -/
  sw : gridTime g (k N) = 60 * Real.log 𝔪
  /-- `ρ > 0`. -/
  hρ : 0 < ρ
  /-- `ρ` is below the cap of the continuation. -/
  hρV : ρ ≤ 1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ)
  /-- The root exists at the first join. -/
  root0 : (rootPath E γ ρ m g ω (k 0)).isSome
  /-- The row tests of the stages of the prefix. -/
  tests : ∀ r ≤ j, StageTestOKE E 𝔪 γ 𝔟 ρ m g ℰ k (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k)
    (TwRowNode_obs γ B m jstar) (TwRowNode_obs γ B m jstar) (𝔟 ^ (-(dExp / 200)))
    (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω r
  /-- The jumps at the joins of the prefix. -/
  jump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)
  /-- The steps of the good draws lie in the correction ball. -/
  stepB : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
    ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) <
      1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ
  /-- The steps of the good draws lie in the ball of the expansion, and its remainder is at most
  `(l²)^{−3}` per unit time. -/
  stepT : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) →
    ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ +
        (gridTime g (i + 1) - gridTime g i) <
          1 / C₁ * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-A₁) * ρ ∧
      C₁ * (TwRowNode_K c * (l : ℝ) ^ 2) ^ A₁ *
          (‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
        ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)
  /-- `𝔟 ≤ l²`. -/
  bL : 𝔟 ≤ (l : ℝ) ^ 2
  /-- The number of stages is at most `60 log 𝔪`. -/
  NT : (N : ℝ) ≤ 60 * Real.log 𝔪

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv C₁ A₁ : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

/-- The path of the prefix up to the node `i'` of stage `s`: under the ordinary condition at the
nodes before `i'`, every run of a stage `r ≤ s` succeeds up to `i'`, the node condition holds
along it, and the stopping index of the stage lies beyond `i'`. -/
theorem TwRowNode_runPath
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv C₁ A₁ B jstar m g ℰ k ω N j)
    (s i' : ℕ) (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1))
    (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      TwRowNode_Ord E 𝔪 γ 𝔟 CP Cv Δ B m (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    i' ≤ n ∧ (∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪) ∧ ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤
        stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r := by
  exact TwRowNode_path H.env g ℰ k ω H.symm H.mono N j s i' H.jN H.kN H.s0 H.sw H.hρ H.hρV
    H.root0 (fun r hr => (H.tests r hr).1) H.jump H.stepB hsj hlo hhi hlast hOrd

/-- The variance of a step of the grid is the difference of the variances at its two ends. -/
private theorem rowFourth_stepVar (g : GridNodes n) (γ : ℝ) {i : ℕ} (hi : i < n) :
    g.stepVarN γ i = remVar γ (gridTime g i) - remVar γ (gridTime g (i + 1)) := by
  have e1 : (⟨i, hi⟩ : Fin n).castSucc = ⟨min i n, Nat.lt_succ_of_le (min_le_right i n)⟩ :=
    Fin.ext (by simp [min_eq_left hi.le])
  have e2 : (⟨i, hi⟩ : Fin n).succ =
      ⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right (i + 1) n)⟩ :=
    Fin.ext (by simp [min_eq_left (Nat.succ_le_of_lt hi)])
  simp only [GridNodes.stepVarN, hi, ↓reduceDIte, GridNodes.stepVar, gridTime, e1, e2]

/-- One node of the run of stage `r` with the node condition: the change of a tracked observable
`X` (powers `𝒬^j1`, `j ≤ J`, and the column moment) is the drift plus the primitive plus the
second-order term of the node, up to `(l²)^{−3}` times the step of time. -/
theorem TwRowNode_step {J : ℕ}
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv (edgeRow_C₁ J) (edgeRow_A₁ J) B jstar m g ℰ k
      ω N j)
    (r i : ℕ) (hri : k r ≤ i) (hir : i < k (r + 1)) (hin : i < n)
    (ht : gridTime g i ≤ 60 * Real.log 𝔪) (hord : TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)))
    (X : RespData l → Matrix (Site l) (Site l) ℂ) (hX : X ∈ baseObs (l := l) J) (a b : Site l) :
    ‖X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)) a b -
        X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) a b -
        ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
          genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ X
            ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0))
            (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) a b -
        gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω i (i + 1)
          a b -
        ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
              (fun _ d => X d) i) (gridX g γ i ω) a b *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i)
              (gridX g γ i ω) a b).trace)‖ ≤
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hγ := h.hγ
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hslo : dExp * Real.log 𝔟 ≤ gridTime g i :=
    H.s0 ▸ stb_time_mono g ((H.mono.monotone (Nat.zero_le r)).trans hri)
  obtain ⟨-, hsome, hβV, hroot, hinv, hcap, hgap, -⟩ :=
    TwRowNode_node h g ℰ k ω H.symm H.mono r i hri hir hslo ht H.hρ H.hρV hord
  obtain ⟨-, hbd, -⟩ :=
    TwRowNode_bundle h g ℰ k ω H.symm H.mono r i hri hir hslo ht H.hρ H.hρV hord
  obtain ⟨h𝔪V, hVγ, hγV, hVY, hYV, hlV⟩ := TwRowNode_caps h
  set V := TwRowNode_K c * (l : ℝ) ^ 2 with hVdef
  have hV0 : 0 < V := h𝔪0.trans_le h𝔪V
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set L := Real.log (1 / (𝔪 * γ)) with hL
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + L) with hp
  set p' : (Site l → ℝ) × ℝ := (gridX g γ (i + 1) ω, gridTime g (i + 1) + L) with hp'
  have hRSH : RealSym H0 := passDiagTests_base_realSym m.im ℰ H.symm ω (r + 1)
  have hrv : ∀ s, remVar (1 / 𝔪) (s + L) = remVar γ s := fun s =>
    ((remVar_shift h𝔪0 hγ h.hγ𝔪 s).2).symm
  have hVγ' : V⁻¹ ≤ 1 / 𝔪 := by
    rw [one_div]
    exact inv_anti₀ h𝔪0 h𝔪V
  have hγV' : 1 / 𝔪 ≤ V := ((div_le_one h𝔪0).2 h𝔪1).trans (h𝔪1.trans h𝔪V)
  have hβV' : (remVar (1 / 𝔪) p.2)⁻¹ ≤ V := by
    rw [hp]
    dsimp only
    rw [hrv]
    exact hβV
  have hinv' : InvBound (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) := by
    rw [one_div_one_div]
    exact hinv
  have hcap' : FieldCap (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) V := by
    rw [one_div_one_div]
    exact hcap
  have hdd : stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i =
      Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀ := by
    simp only [stageRunDataE]
    exact baseData_shift h𝔪0 hγ H0 E m.im _ _ ν₀
  rw [hdd] at hgap
  have hτ : p'.2 - p.2 = gridTime g (i + 1) - gridTime g i := by
    rw [hp, hp']
    dsimp only
    ring
  have hτ0 : p.2 ≤ p'.2 := by
    have := stb_time_mono g (Nat.le_succ i)
    linarith [hτ]
  have hball' : ‖p'.1 - p.1‖ + (p'.2 - p.2) <
      1 / edgeRow_C₁ J * V ^ (-edgeRow_A₁ J) * ρ := by
    rw [hτ]
    exact (H.stepT i hin hdraw).1
  obtain ⟨-, -, hexp⟩ := (baseStep_expand (4 / 3) (by norm_num) J).choose_spec.choose_spec
  have e : ‖baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀ p' a b -
        baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀ p a b -
        ((p'.2 - p.2 : ℝ) : ℂ) * genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p a b -
        (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) *
          comparisonStep_lin (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p y a b) -
        ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
            (comparisonStep_quad (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p a b *ᵥ
              fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
          (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad (baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀) p a b).trace)‖ ≤
      edgeRow_C₁ J * V ^ edgeRow_A₁ J * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) :=
    hexp l H0 E (1 / 𝔪) m.im V ρ p p' ν₀ hRSH hγ' hY hVγ' hγV' hVY hYV hlV hβV' hroot hinv'
      hcap' hgap H.hρ H.hρV hτ0 hball' X hX a b
  set F := baseObsFn H0 E (1 / 𝔪) m.im ρ X ν₀ with hFdef
  have hFp : F p a b = X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) a b := by
    have h1 : F p = X (Anderson2D.Stage.baseBranch H0 E (1 / 𝔪) m.im
        (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀) p) := by
      simp only [hFdef, baseObsFn, Anderson2D.Stage.baseBranch, stepTestBound_nu]
    rw [h1, hbd]
  have hrun : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i = some ν₀ := by
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
    rw [hν₀, hν, Option.getD_some]
  have hFp' : F p' a b = X (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)) a b := by
    rw [stageRunDataE, stageRunE_succ E 𝔪 γ 𝔟 ρ m g ℰ k ω r i hri, hrun, Option.bind_some]
    exact (congrArg (fun A : Matrix (Site l) (Site l) ℂ => A a b)
      (baseStep_shift h𝔪0 hγ H0 E m.im ρ X ν₀ (gridX g γ (i + 1) ω) (gridTime g (i + 1))).2).symm
  have hF : stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i = fun Z => F (Z, p.2) :=
    funext fun Z => stageObsFnE_eq_run E 𝔪 γ 𝔟 ρ m g ℰ k H.mono ω r i hri hir X Z h𝔪0 hγ
  have hv : g.stepVarN γ i = remVar γ (gridTime g i) - remVar γ (gridTime g (i + 1)) :=
    rowFourth_stepVar g γ hin
  have hv0 : 0 ≤ g.stepVarN γ i := by
    rw [hv]
    have := stb_time_mono g (Nat.le_succ i)
    have h1 : remVar γ (gridTime g (i + 1)) ≤ remVar γ (gridTime g i) := by
      unfold remVar
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hγ.le
    linarith
  have hdZ : ∀ y, p'.1 y - p.1 y = Real.sqrt (g.stepVarN γ i) * drawAt ω i y := by
    intro y
    have h1 := congrFun (gridX_succ_sub g γ i hin ω) y
    rw [Pi.sub_apply] at h1
    exact h1
  have hlin : (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y a b) =
      gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d)) ω i (i + 1)
        a b := by
    simp only [gridPrimitive, Nat.Ico_succ_singleton, Finset.sum_singleton, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hdZ y]
    simp only [comparisonStep_lin, Matrix.of_apply, hp]
    push_cast
    ring
  have hess : stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => X d) i)
      (gridX g γ i ω) a b = comparisonStep_quad F p a b := by
    rw [hF]
    simp only [stageHess, comparisonStep_quad, hp]
  have hdZv : (fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) =
      (Real.sqrt (g.stepVarN γ i) : ℂ) • fun y => ((drawAt ω i y : ℝ) : ℂ) := by
    funext y
    rw [hdZ y, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hc : (Real.sqrt (g.stepVarN γ i) : ℂ) * (Real.sqrt (g.stepVarN γ i) : ℂ) =
      (g.stepVarN γ i : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hv0
  have hrv' : remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2 = g.stepVarN γ i := by
    rw [hp, hp']
    dsimp only
    rw [hrv, hrv, hv]
  have hquad : (1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
        (comparisonStep_quad F p a b *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
      (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
        (comparisonStep_quad F p a b).trace =
      ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
            (comparisonStep_quad F p a b *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (comparisonStep_quad F p a b).trace) := by
    rw [hdZv, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hrv', smul_eq_mul,
      smul_eq_mul]
    push_cast
    linear_combination (1 / 2 : ℂ) * ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
      (comparisonStep_quad F p a b *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ))) * hc
  rw [hFp, hFp', hlin, hquad, hτ] at e
  rw [hess]
  exact e.trans (H.stepT i hin hdraw).2

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The column moment of `Ordinary` normalized by the cap at the frozen time: the last
row observable. -/
def TwRowFourth_obs (γ : ℝ) (B : ℝ → ℝ) (m : ℂ) :
    RespData l → RespData l → Matrix (Site l) (Site l) ℂ :=
  fun d₀ d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 /
    B (Real.log (m.im ^ 2 * γ / d₀.β)) : ℝ) : ℂ)

end

section

variable {l : ℕ} [NeZero l]

/-- The drift of the column moment at a node of the run of stage `r` with the ordinary condition
(§17.4): `Re 𝓛‖Y_x‖⁴_{4,c}/B ≤ −(115/121)X_x + 363C_P²/B + K₂(1 + log 𝔪)²𝔟^{−dExp/36}`, from
(17.9) [eq:W9] and the smoothing (17.8) [eq:W8], with `X_x = ‖Y_x‖⁴_{4,c}/B` and
`B = B(s_i)` the allowance at the node. -/
theorem TwRowFourth_nodeDrift (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
      [∀ k, MeasurableSpace (Ωs k)] {E 𝔪 γ 𝔟 ρ c C Δ Ab CP Cv Bs : ℝ} {B : ℝ → ℝ} {m : ℂ}
      (_ : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    0 < ρ → ρ ≤ 1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ) →
    0 < Bs → (∀ s, Bs ≤ B s) → ∀ r i : ℕ, k r ≤ i → i < k (r + 1) →
      dExp * Real.log 𝔟 ≤ gridTime g i → gridTime g i ≤ 60 * Real.log 𝔪 →
      TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i → 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242 →
      242 * CP ^ 2 ≤ B (gridTime g i) → ∀ x : Site l,
      (genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
          (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ))
          ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0))
          (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) x x).re /
          B (gridTime g i) ≤
        -(115 / 121) * (wNorm 4 (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).mass
            (Stage.colY (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) x) ^ 4 /
            B (gridTime g i)) +
          363 * CP ^ 2 / B (gridTime g i) +
          K₂ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) := by
  obtain ⟨K₂, hK₂, hdr⟩ := rowFourth_drift (4 / 3) (1 * (2 * B₀ + 64)) (by norm_num)
    (by linarith)
  refine ⟨K₂, hK₂, ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ c C Δ Ab CP Cv Bs B m h g ℰ k ω hs hk hρ hρV hBs hBB r i hji hij
    hslo ht hord h242 hCPB x
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  obtain ⟨hst, hbd, hstep, -, hRSd, hQ, -, hε, hε0, -⟩ :=
    TwRowNode_bundle h g ℰ k ω hs hk r i hji hij hslo ht hρ hρV hord
  obtain ⟨hRS, -, -, h𝔪1, hbr, hpU, hinv, hPS⟩ := hst
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i with hd
  set Bi := B (gridTime g i) with hB
  set N : ℝ := 1 / (1 / 𝔪 * m.im) with hN
  set d2 := branchData' H0 N E (1 / 𝔪) ν p with hd2
  have hO : TwRowNode_Ord E 𝔪 γ 𝔟 CP Cv Δ B m d (gridTime g i) := by
    rw [hd, stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hji hij]
    exact hord.2
  obtain ⟨-, -, -, -, -, hJB, hBm, -, hsm⟩ := hO
  have hbd' : Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p (ν p) = d := by
    simpa only [Anderson2D.Stage.baseBranch] using hbd
  obtain ⟨hm2, hmass2, hC2, hQd2⟩ := rowFourth_data (H0 := H0) (E := E) (ν := ν) hγ hY p
  rw [hbd'] at hm2 hmass2 hC2 hQd2
  have hmd : d2.m = d.m := hm2.symm
  have hmassd : d2.mass = d.mass := funext fun a => (hmass2 a).symm
  have hCd : d2.C = d.C := hC2.symm
  have hQdd : d2.Qd = d.Qd := hQd2.symm
  have hmass := (field_markov d hRSd).2.2.2.2.1
  have hm0 : 0 < d.m := hRSd.2.1
  have hd2m : d2.m = N := by simp only [hd2, branchData']
  have hNm : N = d.m := hd2m.symm.trans hmd
  have hN0 : 0 < N := by
    rw [hNm]
    exact hm0
  rw [hbd] at hinv hPS
  have hIB : InvBound d2 (4 / 3) :=
    TwRowFourth_invBound_scale one_pos hQdd (fun a => by rw [hmassd, one_mul]) hinv
  have hPS2 : PolySize d2 𝔪 (1 * (2 * B₀ + 64)) := by
    obtain ⟨h1, h2, h3, h4⟩ := hPS
    exact ⟨h1, fun y => by rw [hmassd]; exact h2 y, by rw [hmd]; exact h3,
      by rw [hmd]; exact h4⟩
  have hgap : AnalyticGap (analyticQ d2.G d2.β) (1 / 4) := by
    have e : analyticQ d2.G d2.β = analyticQ d.G d.β := by
      rw [← hbd']
      have hY' : (m.im : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
      ext a b
      simp only [hd2, analyticQ, branchData', Anderson2D.Stage.baseData, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [e]
    exact hQ
  have hJ2 : d2.J 0 = d.J 0 := by
    simp only [RespData.J, RespData.D, mul_zero, pow_zero, mul_one, hmd, hmassd, hCd]
  have h12 : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h.h𝔟.le (by norm_num [dExp])
  have hBN : Bi ≤ N := by
    rw [hNm]
    exact hBm.trans (mul_le_of_le_one_right hm0.le h12)
  have hB0 : 0 < Bi := hBs.trans_le (hBB _)
  have hϵ0 : 0 ≤ 𝔟 ^ (-(dExp / 10000)) := Real.rpow_nonneg h𝔟0.le _
  have hP : pKer d2 = pKer d := by
    ext a b
    simp only [pKer, RespData.P, RespData.D, Matrix.of_apply, hmd, hmassd, hCd]
  have hsm2 : ∀ f : Site l → ℝ, fieldNorm 2 d2.mass (pKer d2 *ᵥ f) ≤
      CP * fieldNorm 1 d2.mass f + 𝔟 ^ (-(dExp / 10000)) * fieldNorm 2 d2.mass f := fun f => by
    rw [hP, hmassd]
    exact hsm f
  have hev : (fun q => baseObsFn H0 E (1 / 𝔪) m.im ρ
      (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ)) ν₀ q x x) =ᶠ[𝓝 p]
      fun q => ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2 (fun _ => 1) x : ℝ) : ℂ) := by
    filter_upwards [hbr.1.mem_nhds hpU] with q hq
    simp only [baseObsFn, hstep q hq, Option.getD_some, diagonal_apply_eq]
    rw [TwRowFourth_w4_colY (H0 := H0) (E := E) (ν := ν) hγ hY q]
  have hgen : genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ
      (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ)) ν₀) p x x =
      gen (1 / 𝔪) (fun q => ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2 (fun _ => 1) x :
        ℝ) : ℂ)) p := by
    simp only [genM, Matrix.of_apply]
    exact loc_gen_congr _ hev
  have hscale : gen (1 / 𝔪) (fun q => ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2
      (fun _ => 1) x / Bi : ℝ) : ℂ)) p = ((Bi⁻¹ : ℝ) : ℂ) * gen (1 / 𝔪) (fun q =>
        ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2 (fun _ => 1) x : ℝ) : ℂ)) p := by
    have hc : ((Bi⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hB0).ne'
    rw [← rowFourth_gen_mul _ _ hc]
    refine congrArg (fun F => gen (1 / 𝔪) F p) (funext fun q => ?_)
    push_cast
    ring
  have H := hdr l H0 N E (1 / 𝔪) 𝔪 Bi (1 / 4) CP (𝔟 ^ (-(dExp / 10000))) ν
    (stepTestBound_U (TwRowNode_K c * (l : ℝ) ^ 2) ρ p) p x hRS hγ hN0 h𝔪1 hbr hpU hIB hPS2
    (by norm_num) (by norm_num) hgap
    hB0 (hJ2 ▸ hJB) hBN hϵ0 h242 hCPB hsm2
  have hcolp : Warm.colY d2 2 (fun _ => 1) x = wNorm 4 d.mass (Stage.colY d x) ^ 4 := by
    rw [← hbd']
    exact (TwRowFourth_w4_colY (H0 := H0) (E := E) (ν := ν) hγ hY p x).symm
  have hJN : d2.J 0 / N = d.J 0 / d.m := by rw [hJ2, hNm]
  have h36 : (d2.J 0 / N) ^ (1 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 36)) := by
    rw [hJN]
    refine (Real.rpow_le_rpow hε0 hε (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔟0.le]
    exact congrArg (fun t : ℝ => 𝔟 ^ t) (by ring)
  rw [hscale, hcolp] at H
  rw [hgen, div_eq_inv_mul]
  have e : (((Bi⁻¹ : ℝ) : ℂ) * gen (1 / 𝔪) (fun q => ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q)
      2 (fun _ => 1) x : ℝ) : ℂ)) p).re = Bi⁻¹ * (gen (1 / 𝔪) (fun q =>
        ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2 (fun _ => 1) x : ℝ) : ℂ)) p).re := by
    rw [Complex.re_ofReal_mul]
  rw [e] at H
  have hK := mul_le_mul_of_nonneg_left h36
    (mul_nonneg hK₂.le (sq_nonneg (1 + Real.log 𝔪)))
  linarith

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 γ 𝔟 ρ : ℝ} {B : ℝ → ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The primitive of a node scales with a constant factor of the observable. -/
private theorem rowFourth_prim_mul (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs)
    (F G : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (c : ℂ) (i : ℕ)
    (h : ∀ Z a b, F i Z a b = c * G i Z a b) (a b : Site l) :
    gridPrimitive g γ F ω i (i + 1) a b = c * gridPrimitive g γ G ω i (i + 1) a b := by
  have e : (fun Z => F i Z a b) = fun Z => c * G i Z a b := funext fun Z => h Z a b
  simp only [gridPrimitive, Nat.Ico_succ_singleton, Finset.sum_singleton, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, e, rowFourth_fd_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The second-order term of a node scales with a nonzero constant factor of the observable. -/
private theorem rowFourth_hess_mul (F G : (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (c : ℂ)
    (hc : c ≠ 0) (h : ∀ Z a b, F Z a b = c * G Z a b) (Z : Site l → ℝ) (a b : Site l)
    (w : Site l → ℂ) :
    w ⬝ᵥ (stageHess F Z a b *ᵥ w) - (stageHess F Z a b).trace =
      c * (w ⬝ᵥ (stageHess G Z a b *ᵥ w) - (stageHess G Z a b).trace) := by
  have e : stageHess F Z a b = c • stageHess G Z a b := by
    ext y y'
    have e1 : (fun Z' => F Z' a b) = fun Z' => c * G Z' a b := funext fun Z' => h Z' a b
    simp only [stageHess, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, e1,
      rowFourth_iter_mul c hc]
  rw [e, smul_mulVec, dotProduct_smul, trace_smul, smul_eq_mul, smul_eq_mul, mul_sub]

/-- The normalized column moment of the row tests at a node `i` of stage `r` is `B(s_i)⁻¹` times
the column moment: the frozen time of the cap is `log(Y²γ/β_i) = s_i`. -/
private theorem rowFourth_obsFn (hγ : 0 < γ) (hY : 0 < m.im) (hk : StrictMono k) (r i : ℕ)
    (hri : k r ≤ i) (hir : i < k (r + 1)) (Z : Site l → ℝ) (a b : Site l) :
    stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (TwRowFourth_obs γ B m) i Z a b =
      ((B (gridTime g i))⁻¹ : ℝ) *
        stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ)) i Z a b :=
    by
  have hβ : (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).β = m.im ^ 2 * remVar γ (gridTime g i) := by
    rw [← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i hri hir]
    simp only [stageRunDataE, baseData]
  have hlog : Real.log (m.im ^ 2 * γ / (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i).β) = gridTime g i := by
    have e2 : m.im ^ 2 * γ / (m.im ^ 2 * remVar γ (gridTime g i)) = Real.exp (gridTime g i) := by
      rw [remVar, Real.exp_neg]
      have := Real.exp_pos (gridTime g i)
      field_simp
    rw [hβ, e2, Real.log_exp]
  simp only [stageObsFnE, TwRowFourth_obs, hlog]
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq]
    push_cast
    ring
  · simp [diagonal_apply_ne _ hab]

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv Bs : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

/-- One node of the run of stage `r` for the column moment, divided by `B_i = B(s_i)`:
`X_x(i+1)B_{i+1}/B_i − X_x(i) − τ_i Re 𝓛‖Y_x‖⁴/B_i − Re(primitive + second-order term of the
normalized moment)` is at most `(l²)^{−3}τ_i/B_i`. -/
theorem TwRowFourth_nodeEq {J : ℕ}
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv (edgeRow_C₁ J) (edgeRow_A₁ J) B jstar m g ℰ k
      ω N j)
    (hBs : 0 < Bs) (hBB : ∀ s, Bs ≤ B s) (r i : ℕ) (hri : k r ≤ i) (hir : i < k (r + 1))
    (hin : i < n)
    (ht : gridTime g i ≤ 60 * Real.log 𝔪) (hord : TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) (x : Site l) :
    |wNorm 4 (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)).mass
          (Stage.colY (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)) x) ^ 4 /
          B (gridTime g i) -
        wNorm 4 (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).mass
          (Stage.colY (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) x) ^ 4 /
          B (gridTime g i) -
        (gridTime g (i + 1) - gridTime g i) *
          ((genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
            (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ))
            ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0))
            (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) x x).re /
            B (gridTime g i)) -
        (gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (TwRowFourth_obs γ B m))
          ω i (i + 1) x x).re -
        (((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
              (TwRowFourth_obs γ B m) i) (gridX g γ i ω) x x *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (TwRowFourth_obs γ B m) i)
              (gridX g γ i ω) x x).trace)).re| ≤
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) /
        B (gridTime g i) := by
  have h := H.env
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hγ := h.hγ
  set Bi := B (gridTime g i) with hB
  have hB0 : 0 < Bi := hBs.trans_le (hBB _)
  set Xu : RespData l → Matrix (Site l) (Site l) ℂ :=
    fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ) with hXu
  have hX : Xu ∈ baseObs (l := l) J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hn := TwRowNode_step H r i hri hir hin ht hord hdraw Xu hX x x
  have hc0 : ((Bi⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hB0).ne'
  have hF : ∀ Z a b, stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (TwRowFourth_obs γ B m) i Z a b =
      ((Bi⁻¹ : ℝ) : ℂ) * stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fun _ d => Xu d) i Z a b :=
    fun Z a b => rowFourth_obsFn hγ hY H.mono r i hri hir Z a b
  rw [rowFourth_prim_mul g γ ω _ _ _ i hF x x,
    rowFourth_hess_mul _ _ _ hc0 hF (gridX g γ i ω) x x]
  have e : ∀ u v : ℂ, u * (((Bi⁻¹ : ℝ) : ℂ) * v) = ((Bi⁻¹ : ℝ) : ℂ) * (u * v) :=
    fun u v => by ring
  rw [e, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hA := (Complex.abs_re_le_norm _).trans hn
  refine rowFourth_abs_div hB0 ((le_of_eq ?_).trans hA)
  refine congrArg abs ?_
  simp only [Complex.sub_re, Complex.re_ofReal_mul, hXu, diagonal_apply_eq, Complex.ofReal_re]

end

section

variable {l : ℕ} [NeZero l]

/-- The constant `K₂` of the drift of the column moment at the nodes (`TwRowFourth_nodeDrift`). -/
def TwRowFourth_K₂ (B₀ : ℝ) : ℝ :=
  if h : 0 ≤ B₀ then (TwRowFourth_nodeDrift B₀ h).choose else 1

/-- The drift bound of the column moment with the constant `TwRowFourth_K₂`. -/
theorem TwRowFourth_K₂_spec {B₀ : ℝ} (hB₀ : 0 ≤ B₀) : 0 < TwRowFourth_K₂ B₀ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
      [∀ k, MeasurableSpace (Ωs k)] {E 𝔪 γ 𝔟 ρ c C Δ Ab CP Cv Bs : ℝ} {B : ℝ → ℝ} {m : ℂ}
      (_ : TwRowNode_Env l E 𝔪 γ 𝔟 c C Δ Ab B₀ m) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    0 < ρ → ρ ≤ 1 / (1000 * (4 / 3)) * (TwRowNode_K c * (l : ℝ) ^ 2) ^ (-18 : ℝ) →
    0 < Bs → (∀ s, Bs ≤ B s) → ∀ r i : ℕ, k r ≤ i → i < k (r + 1) →
      dExp * Real.log 𝔟 ≤ gridTime g i → gridTime g i ≤ 60 * Real.log 𝔪 →
      TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i → 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242 →
      242 * CP ^ 2 ≤ B (gridTime g i) → ∀ x : Site l,
      (genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
          (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ))
          ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0))
          (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) x x).re /
          B (gridTime g i) ≤
        -(115 / 121) * (wNorm 4 (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).mass
            (Stage.colY (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) x) ^ 4 /
            B (gridTime g i)) +
          363 * CP ^ 2 / B (gridTime g i) +
          TwRowFourth_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) := by
  unfold TwRowFourth_K₂
  rw [dite_eq_left hB₀]
  exact (TwRowFourth_nodeDrift B₀ hB₀).choose_spec

/-- The normalized column moment `X_x(i) = ‖Y_x‖⁴_{4,c}/B(s_i)` of `Ordinary` along the
run of stage `r`. -/
def TwRowFourth_X {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 γ 𝔟 ρ : ℝ) (B : ℝ → ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i : ℕ) (x : Site l) : ℝ :=
  wNorm 4 (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).mass
      (Stage.colY (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) x) ^ 4 /
    B (gridTime g i)

end

section

variable {l : ℕ} [NeZero l]
variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv Bs : ℝ} {B : ℝ → ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

/-- The barrier of the column moment along the run of stage `r` (§17.4): on the nodes
`k_r ≤ e' ≤ e` before the stop where the ordinary condition holds,
`X_x(e') ≤ max(X_x(k_r), 2/7) + τ_max/5 + 𝔟^{−dExp/200} + (l²)^{−4} + (l²)^{−3}·60 log 𝔪/B_*`. -/
theorem TwRowFourth_stage {J : ℕ}
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv (edgeRow_C₁ J) (edgeRow_A₁ J) B jstar m g ℰ k
      ω N j)
    (hBs : 0 < Bs) (hBB : ∀ s, Bs ≤ B s) (h2976 : 2976 * CP ^ 2 ≤ Bs)
    (h242 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242)
    (hcap : ∀ s t, dExp * Real.log 𝔟 ≤ s → s ≤ t → B s ≤ Real.exp ((t - s) / 4) * B t)
    {τm : ℝ} (hτm0 : 0 ≤ τm) (hτm : τm ≤ 1 / 100)
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm)
    (hsm : TwRowFourth_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) +
      𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) / Bs ≤
        1 / 100)
    (r e : ℕ) (hr : r ≤ j) (hre : k r ≤ e) (her : e ≤ k (r + 1)) (hen : e ≤ n)
    (heb : e - k r ≤ stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r)
    (ht : ∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : ∀ i, k r ≤ i → i < e → TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω i) (x : Site l)
    (e' : ℕ) (he'1 : k r ≤ e') (he'2 : e' ≤ e) :
    TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω r e' x ≤
      max (TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω r (k r) x) (2 / 7) + τm / 5 +
        (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
          ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs) := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  obtain ⟨hK₂, hdrift⟩ := TwRowFourth_K₂_spec h.hB₀
  set K₂ := TwRowFourth_K₂ B₀ with hK₂def
  set X : ℕ → ℝ := fun i => TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω r i x with hXdef
  set τ : ℕ → ℝ := fun i => gridTime g (i + 1) - gridTime g i with hτdef
  set Bf : ℕ → ℝ := fun i => B (gridTime g i) with hBf
  set tol := 𝔟 ^ (-(dExp / 200)) with htol
  set tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with htolχ
  set ε₀ := ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) with hε₀
  have hε₀0 : 0 ≤ ε₀ := Real.rpow_nonneg (by positivity) _
  have htol0 : 0 ≤ tol := Real.rpow_nonneg h𝔟0.le _
  have htolχ0 : 0 ≤ tolχ := Real.rpow_nonneg (by positivity) _
  have hK₂t : 0 ≤ K₂ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) :=
    mul_nonneg (mul_nonneg hK₂.le (sq_nonneg _)) (Real.rpow_nonneg h𝔟0.le _)
  have hε₀B : 0 ≤ ε₀ / Bs := div_nonneg hε₀0 hBs.le
  have hBfs : ∀ i, Bs ≤ Bf i := fun i => hBB _
  have hBf0 : ∀ i, 0 < Bf i := fun i => hBs.trans_le (hBfs i)
  have hτ0 : ∀ i, 0 ≤ τ i := fun i => sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hs0 : ∀ i, k 0 ≤ i → dExp * Real.log 𝔟 ≤ gridTime g i := fun i hi =>
    H.s0 ▸ stb_time_mono g hi
  have heb' : e ≤ k r + stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r := by omega
  obtain ⟨hdrawT, hprimT, hchaosT⟩ := H.tests r hr
  have hmem : TwRowFourth_obs (l := l) γ B m ∈ TwRowNode_obs (l := l) γ B m jstar :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hX0 : ∀ i, 0 ≤ X i := fun i => div_nonneg (by positivity) (hBf0 i).le
  set Pn : ℕ → ℝ := fun i => (gridPrimitive g γ
    (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (TwRowFourth_obs γ B m)) ω i (i + 1) x x).re with hPn
  set Hn : ℕ → ℂ := fun i => ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
    ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
        (TwRowFourth_obs γ B m) i) (gridX g γ i ω) x x *ᵥ
        fun y => ((drawAt ω i y : ℝ) : ℂ)) -
      (stageHess (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (TwRowFourth_obs γ B m) i)
        (gridX g γ i ω) x x).trace) with hHn
  -- one node
  have hnode : ∀ i, k r ≤ i → i < e →
      X (i + 1) ≤ X i + τ i * (1 / 5 - 7 / 10 * X i) + Pn i + (Hn i).re + ε₀ * τ i / Bs := by
    intro i hri hie
    have hir : i < k (r + 1) := lt_of_lt_of_le hie her
    have hin : i < n := lt_of_lt_of_le hie hen
    have hti := ht i hie.le
    have hordi := hord i hri hie
    have hdi := hdrawT i hri (lt_of_lt_of_le hie heb') hin
    have hEq := TwRowFourth_nodeEq H hBs hBB r i hri hir hin hti hordi hdi x
    have hk0i : k 0 ≤ i := (H.mono.monotone (Nat.zero_le r)).trans hri
    have hD := hdrift l h g ℰ k ω H.symm H.mono H.hρ H.hρV hBs hBB r i hri hir
      (hs0 i hk0i) hti hordi h242
      (by have := hBfs i; nlinarith [sq_nonneg CP]) x
    have hratio : Bf i ≤ Real.exp (τ i / 4) * Bf (i + 1) :=
      hcap _ _ (hs0 i hk0i) (stb_time_mono g (Nat.le_succ i))
    -- `X_i ≤ 1`
    have hsome : (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome := by
      rw [stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k H.mono ω r i hri hir]
      exact hordi.1
    have hRS := rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω H.symm H.mono h.hγ h𝔪0 hY h.h𝔟 r i hri
      hir.le hsome
    have hO : TwRowNode_Ord E 𝔪 γ 𝔟 CP Cv Δ B m (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)
        (gridTime g i) := by
      rw [stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k H.mono ω r i hri hir]
      exact hordi.2
    have hJB := hO.2.2.2.2.2.1
    have hw0J : wNorm 4 (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).mass
        (Stage.colY (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) x) ^ 4 ≤
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).J 0 := by
      rw [rowBarrier_w4_D _ hRS x]
      have := le_ciSup (f := fun a => ∑ b, (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).mass b *
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).rho a b ^ (2 * 0) *
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).D a b ^ 2) (Set.finite_range _).bddAbove x
      simpa only [RespData.J, mul_zero, pow_zero, mul_one] using this
    have hX1 : X i ≤ 1 := by
      change _ / Bf i ≤ 1
      rw [div_le_one (hBf0 i)]
      exact hw0J.trans hJB
    -- single nodes
    have hib : i + 1 ≤ k r + stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r := by
      omega
    have hP1 : |Pn i| ≤ tol :=
      (Complex.abs_re_le_norm _).trans ((rowNode_entry_le_opNorm _ x x).trans
        (hprimT _ hmem i (i + 1) hri (Nat.le_succ i) hib))
    have hH1 : |(Hn i).re| ≤ tolχ := by
      have h1 := hchaosT _ hmem i (i + 1) hri (Nat.le_succ i) hib x x
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
      exact (Complex.abs_re_le_norm _).trans h1
    set G := (genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
          (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ))
          ((stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).getD 0))
          (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ))) x x).re with hG
    set w1 := wNorm 4 (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)).mass
          (Stage.colY (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1)) x) ^ 4 with hw1
    set w0 := wNorm 4 (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).mass
          (Stage.colY (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) x) ^ 4 with hw0
    set c₁ := 363 * CP ^ 2 / Bf i + K₂ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) with hc₁
    set er := w1 / Bf i - w0 / Bf i - τ i * (G / Bf i) - Pn i - (Hn i).re with her'
    have hXi : X i = w0 / Bf i := rfl
    have hXi1 : X (i + 1) = w1 / Bf (i + 1) := rfl
    have her1 : |er| ≤ ε₀ * τ i / Bf i := hEq
    have h363 : 363 * CP ^ 2 / Bf i ≤ 1 / 8 := by
      rw [div_le_iff₀ (hBf0 i)]
      have := hBfs i
      nlinarith [sq_nonneg CP]
    have hc₁0 : 0 ≤ c₁ := add_nonneg (div_nonneg (by positivity) (hBf0 i).le) hK₂t
    have hτi1 : τ i ≤ 1 / 100 := (hτ i hin).trans hτm
    have hetB : ε₀ * τ i / Bf i ≤ ε₀ / Bs := by
      rw [div_le_div_iff₀ (hBf0 i) hBs]
      have h1 : ε₀ * τ i * Bs ≤ ε₀ * 1 * Bs := by
        have := mul_le_mul_of_nonneg_left (hτi1.trans (by norm_num : (1 / 100 : ℝ) ≤ 1)) hε₀0
        exact mul_le_mul_of_nonneg_right this hBs.le
      have h2 : ε₀ * 1 * Bs ≤ ε₀ * Bf i := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (hBfs i) hε₀0
      linarith
    have hA := rowFourth_arith (X := w0 / Bf i) (τ := τ i) (D := G / Bf i)
      (P := Pn i + (Hn i).re) (e := er) (c₁ := c₁) (s := tol + tolχ + ε₀ / Bs)
      (B0 := Bf i) (B1 := Bf (i + 1)) (w1 := w1) (hτ0 i) hτi1 (hX0 i) hX1 (by positivity)
      (hBf0 i) (hBf0 (i + 1)) hratio (by rw [her']; ring) (by rw [hc₁]; linarith) hc₁0
      (by linarith [(abs_le.1 hP1).2, (abs_le.1 hH1).2, (abs_le.1 her1).2])
      (by positivity)
    have hctot : c₁ + τ i / 16 + (τ i * c₁ + (tol + tolχ + ε₀ / Bs)) / 2 ≤ 1 / 5 := by
      have hc₁1 : c₁ ≤ 1 / 8 + 1 / 100 := by rw [hc₁]; linarith
      have : τ i * c₁ ≤ 1 / 100 * (1 / 8 + 1 / 100) :=
        mul_le_mul hτi1 hc₁1 hc₁0 (by norm_num)
      have := hτ0 i
      linarith
    have h1 := mul_le_mul_of_nonneg_left (by linarith : c₁ + τ i / 16 +
      (τ i * c₁ + (tol + tolχ + ε₀ / Bs)) / 2 - 7 / 10 * (w0 / Bf i) ≤
        1 / 5 - 7 / 10 * (w0 / Bf i)) (hτ0 i)
    have h2 : er ≤ ε₀ * τ i / Bs := by
      have := (abs_le.1 her1).2
      have h3 : ε₀ * τ i / Bf i ≤ ε₀ * τ i / Bs :=
        div_le_div_of_nonneg_left (mul_nonneg hε₀0 (hτ0 i)) hBs (hBfs i)
      linarith
    rw [hXi1, hXi]
    linarith
  -- windows
  have hwin0 : ∀ s', k r ≤ s' → ∀ e', s' ≤ e' → e' ≤ e →
      X e' ≤ X s' + (∑ i ∈ Finset.Ico s' e', τ i * (1 / 5 - 7 / 10 * X i)) +
        (gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (TwRowFourth_obs γ B m))
          ω s' e' x x).re + (∑ i ∈ Finset.Ico s' e', Hn i).re +
        ε₀ * (gridTime g e' - gridTime g s') / Bs := by
    intro s' hs' e' hse'
    induction e', hse' using Nat.le_induction with
    | base =>
      intro _
      simp [gridPrimitive]
    | succ e' hse' ih =>
      intro he
      have h1 := ih (by omega)
      have h2 := hnode e' (hs'.trans hse') (by omega)
      have hP : gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
          (TwRowFourth_obs γ B m)) ω s' (e' + 1) =
          gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
            (TwRowFourth_obs γ B m)) ω s' e' +
          gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
            (TwRowFourth_obs γ B m)) ω e' (e' + 1) := by
        simp only [gridPrimitive]
        rw [Finset.sum_Ico_succ_top hse', Nat.Ico_succ_singleton, Finset.sum_singleton]
      rw [Finset.sum_Ico_succ_top hse', Finset.sum_Ico_succ_top hse', hP, Matrix.add_apply,
        Complex.add_re, Complex.add_re]
      have e1 : ε₀ * (gridTime g (e' + 1) - gridTime g s') / Bs =
          ε₀ * (gridTime g e' - gridTime g s') / Bs + ε₀ * τ e' / Bs := by
        simp only [hτdef]
        ring
      rw [e1]
      have : Pn e' = (gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
          (TwRowFourth_obs γ B m)) ω e' (e' + 1) x x).re := by simp only [hPn]
      linarith
  have hwin : ∀ s' e'', k r ≤ s' → s' ≤ e'' → e'' ≤ e →
      X e'' ≤ X s' + (∑ i ∈ Finset.Ico s' e'', τ i * (1 / 5 - 7 / 10 * X i)) +
        (tol + tolχ + ε₀ * (60 * Real.log 𝔪) / Bs) := by
    intro s' e'' hs' hse he
    have h1 := hwin0 s' hs' e'' hse he
    have hb : e'' ≤ k r + stageStop (TwRowNode_OK E 𝔪 γ 𝔟 ρ CP Cv Δ B m g ℰ k ω) k r :=
      he.trans heb'
    have h2 : (gridPrimitive g γ (stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
        (TwRowFourth_obs γ B m)) ω s' e'' x x).re ≤ tol :=
      (Complex.re_le_norm _).trans ((rowNode_entry_le_opNorm _ x x).trans
        (hprimT _ hmem s' e'' hs' hse hb))
    have h3 : (∑ i ∈ Finset.Ico s' e'', Hn i).re ≤ tolχ :=
      (Complex.re_le_norm _).trans (hchaosT _ hmem s' e'' hs' hse hb x x)
    have h4 : ε₀ * (gridTime g e'' - gridTime g s') / Bs ≤ ε₀ * (60 * Real.log 𝔪) / Bs := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε₀0) hBs.le
      have := stb_time_nonneg g s'
      linarith [ht e'' he]
    linarith
  have hB := rowFourth_barrier (i₀ := k r) (K := e) (X := X) (τ := τ) (a := 7 / 10) (c := 1 / 5)
    (δ := τm / 5) (η := tol + tolχ + ε₀ * (60 * Real.log 𝔪) / Bs) (by norm_num) hX0 hτ0
    (by linarith) ?_ hwin e' he'1 he'2
  · rw [show (1 / 5 : ℝ) / (7 / 10) = 2 / 7 by norm_num] at hB
    exact hB
  · intro i hi1 hi2
    have := hτ i (by omega)
    linarith

/-- The column moment across the jump at join `r` (§18.2 [inw:12.2] and the join line of
§17.4): `X_x(k_r) ≤ ‖Y_x‖⁴_{4,c}(Pre_r)/B + 4(t_* + η)(1 + t_* + η)³` when the column moves by
`‖Y⁺_x − Y_x‖⁴_{4,c⁺} ≤ η⁴B` and `‖Y_x‖⁴_{4,c}(Pre_r) ≤ B`, `B = B(s_{k_r})`. -/
theorem TwRowFourth_join {J : ℕ}
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv (edgeRow_C₁ J) (edgeRow_A₁ J) B jstar m g ℰ k
      ω N j)
    (hBs : 0 < Bs) (hBB : ∀ s, Bs ≤ B s) (r : ℕ) (hr : r ≤ j + 1)
    (hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).isSome) (hT0 : 0 ≤ tStar 𝔟)
    (hT : tStar 𝔟 ≤ 1 / 2) {η : ℝ} (hη0 : 0 ≤ η) (x : Site l)
    (hcol : wNorm 4 (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)).mass
        (Stage.colY (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) x -
          Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤
      η ^ 4 * B (gridTime g (k r)))
    (hX : wNorm 4 (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).mass
        (Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤
      B (gridTime g (k r))) :
    TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω r (k r) x ≤
      wNorm 4 (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).mass
          (Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) x) ^ 4 /
        B (gridTime g (k r)) +
      4 * (tStar 𝔟 + η) * (1 + tStar 𝔟 + η) ^ 3 := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := h.hc.trans_le h.hcY
  have hjump := H.jump r hr
  have hpost := rowNode_post E 𝔪 γ 𝔟 ρ m g ℰ k ω r hroot hjump
  have hRSpre : RootState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) :=
    rowBarrier_preRS H.symm H.mono h.hγ h𝔪0 hY h.h𝔟 r hroot
  have hsome : (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).isSome := by
    rw [hpost, Option.isSome_some]
  have hkr : k r < k (r + 1) := H.mono (Nat.lt_add_one r)
  have hRSrun := rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω H.symm H.mono h.hγ h𝔪0 hY h.h𝔟 r (k r)
    le_rfl hkr.le hsome
  -- the two states at the join have the same `𝔪` and `β`, hence the same `h`
  have hrun : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).m = 𝔪 / m.im ∧
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).β =
        m.im ^ 2 * remVar γ (gridTime g (k r)) := by
    simp only [stageRunDataE, baseData, and_self]
  have hpre : (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).m = 𝔪 / m.im ∧
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).β = m.im ^ 2 * remVar γ (gridTime g (k r)) := by
    simp only [stagePreE, stagePreOfE, baseData, and_self]
  have hh := (state_scale_eq (hrun.1.trans hpre.1.symm) (hrun.2.trans hpre.2.symm)).1
  have hν1 : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).ν =
      (jumpState (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν := by
    have e : (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).ν =
        fun a => (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).getD 0 a / (m.im : ℂ) := by
      simp only [stageRunDataE, baseData]
    rw [e, hpost, Option.getD_some]
    funext a
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hY.ne')
  have hν : ∀ a, ‖(stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (k r)).ν a -
      (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).ν a‖ ≤
      |(stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r).y a| * tStar 𝔟 := fun a => by
    rw [hν1]
    exact rowNode_jump_nu _ _ hjump a
  rw [← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k H.mono ω r (k r) le_rfl hkr] at hcol
  unfold TwRowFourth_X
  exact rowFourth_join_data _ _ (field_markov _ hRSpre).2.2.2.2.1
    (field_markov _ hRSrun).2.2.2.2.1 hh hT0 hT hη0 (hBs.trans_le (hBB _)) hν x le_rfl hcol hX

/-- The column moment along the prefix up to the node `i'` of stage `s` (§17.4): with the
start `‖Y_x‖⁴_{4,c} ≤ B/8` at the first join, the jumps of the joins and the barrier along every
stage, `X_x(i') < 1` on the run of stage `s`. -/
theorem TwRowFourth_path {J : ℕ}
    (H : TwRowNode_Run l E 𝔪 γ 𝔟 ρ c C Δ Ab B₀ CP Cv (edgeRow_C₁ J) (edgeRow_A₁ J) B jstar m g ℰ k
      ω N j)
    (hBs : 0 < Bs) (hBB : ∀ s, Bs ≤ B s) (h2976 : 2976 * CP ^ 2 ≤ Bs)
    (h242 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242)
    (hcap : ∀ s t, dExp * Real.log 𝔟 ≤ s → s ≤ t → B s ≤ Real.exp ((t - s) / 4) * B t)
    {τm : ℝ} (hτm0 : 0 ≤ τm) (hτm : τm ≤ 1 / 100)
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm)
    (hsm : TwRowFourth_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) +
      𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) / Bs ≤
        1 / 100)
    (hT0 : 0 ≤ tStar 𝔟) (hT : tStar 𝔟 ≤ 1 / 2) {η : ℝ} (hη0 : 0 ≤ η)
    (hJoin : ∀ r ≤ j + 1, ∀ x, wNorm 4 (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)).mass
        (Stage.colY (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω (k r)) x -
          Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤
      η ^ 4 * B (gridTime g (k r)))
    (hstart : ∀ x, wNorm 4 (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).mass
        (Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) x) ^ 4 ≤
      1 / 8 * B (gridTime g (k 0)))
    (hglob : ((N : ℝ) + 1) * (τm / 5 + (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs) +
        4 * (tStar 𝔟 + η) * (1 + tStar 𝔟 + η) ^ 3) ≤ 1 / 2)
    (s i' : ℕ) (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1))
    (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      TwRowNode_Ord E 𝔪 γ 𝔟 CP Cv Δ B m (stageDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω i) (gridTime g i))
    (x : Site l) :
    TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω s i' x < 1 := by
  have h := H.env
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  obtain ⟨hin', htime, hruns⟩ := TwRowNode_runPath H s i' hsj hlo hhi hlast hOrd
  set σ := 𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
    ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs with hσ
  set jinc := 4 * (tStar 𝔟 + η) * (1 + tStar 𝔟 + η) ^ 3 with hjinc
  set inc := τm / 5 + σ + jinc with hinc
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith [h.h𝔪])
  have hσ0 : 0 ≤ σ := by
    have h1 : 0 ≤ 𝔟 ^ (-(dExp / 200)) := Real.rpow_nonneg h𝔟0.le _
    have h2 : 0 ≤ ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h3 : 0 ≤ ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)) hBs.le
    linarith
  have hjinc0 : 0 ≤ jinc := by positivity
  have hinc0 : 0 ≤ inc := by positivity
  have hsN : (s : ℝ) + 1 ≤ N + 1 := by
    have : s ≤ N := hsj.trans H.jN
    exact_mod_cast Nat.add_le_add_right this 1
  have hsmall : ((s : ℝ) + 1) * inc ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hsN hinc0).trans hglob
  have hB : ∀ i, 0 < B (gridTime g i) := fun i =>
    hBs.trans_le (hBB _)
  -- the stage barrier at a node of a stage `r ≤ s`, `r ≤ j`
  have hstage : ∀ r ≤ s, r ≤ j → ∀ e', k r ≤ e' → e' ≤ min (k (r + 1)) i' →
      TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω r e' x ≤
        max (TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω r (k r) x) (2 / 7) + τm / 5 + σ := by
    intro r hrs hrj e' he1 he2
    obtain ⟨-, hord, hstop⟩ := hruns r hrs
    have hkr : k r ≤ i' := (H.mono.monotone hrs).trans hlo
    exact TwRowFourth_stage H hBs hBB h2976 h242 hcap hτm0 hτm hτ hsm r (min (k (r + 1)) i') hrj
      (le_min (H.mono.monotone (Nat.le_succ r)) hkr) (min_le_left _ _)
      ((min_le_right _ _).trans hin') hstop (fun i hi => htime i (hi.trans (min_le_right _ _)))
      hord x e' he1 he2
  -- the starts of the stages
  have hU : ∀ r ≤ s,
      TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω r (k r) x ≤ 2 / 7 + jinc + r * inc := by
    intro r
    induction r with
    | zero =>
      intro _
      have hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).isSome := by
        simpa only [stagePreRootE] using H.root0
      have hs0 := hstart x
      have h1 := TwRowFourth_join H hBs hBB 0 (Nat.zero_le _) hroot hT0 hT hη0 x
        (hJoin 0 (Nat.zero_le _) x) (hs0.trans (by linarith [hB (k 0)]))
      have h2 : wNorm 4 (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0).mass
          (Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω 0) x) ^ 4 /
          B (gridTime g (k 0)) ≤ 1 / 8 := by
        rw [div_le_iff₀ (hB (k 0))]
        exact hs0
      push_cast
      linarith
    | succ r ih =>
      intro hr1
      have hrs : r ≤ s := by omega
      have hrj : r ≤ j := by omega
      have hk1 : k (r + 1) ≤ i' := (H.mono.monotone hr1).trans hlo
      have hmin : min (k (r + 1)) i' = k (r + 1) := min_eq_left hk1
      have hb := hstage r hrs hrj (k (r + 1)) (H.mono.monotone (Nat.le_succ r)) (by rw [hmin])
      have hU1 := ih hrs
      have hpre : TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω r (k (r + 1)) x ≤
          2 / 7 + jinc + r * inc + τm / 5 + σ := by
        have : max (TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω r (k r) x) (2 / 7) ≤
            2 / 7 + jinc + r * inc :=
          max_le hU1 (by have := mul_nonneg (Nat.cast_nonneg r) hinc0; linarith)
        linarith
      have hpre' : wNorm 4 (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)).mass
          (Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)) x) ^ 4 /
          B (gridTime g (k (r + 1))) =
          TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω r (k (r + 1)) x := by
        rw [TwRowFourth_X, stageRunDataE_eq_pre]
      have hrinc : ((r : ℝ) + 1) * inc ≤ 1 / 2 := by
        have : (r : ℝ) + 1 ≤ s + 1 := by exact_mod_cast Nat.add_le_add_right hrs 1
        exact (mul_le_mul_of_nonneg_right (by linarith) hinc0).trans hsmall
      have hX1 : wNorm 4 (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)).mass
          (Stage.colY (stagePreE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)) x) ^ 4 ≤
          B (gridTime g (k (r + 1))) := by
        rw [← div_le_one (hB _), hpre']
        nlinarith
      have hroot : (stagePreRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact (hruns r hrs).1 _ (H.mono.monotone (Nat.le_succ r)) (by rw [hmin])
      have hj := TwRowFourth_join H hBs hBB (r + 1) (by omega) hroot hT0 hT hη0 x
        (hJoin (r + 1) (by omega) x) hX1
      rw [hpre'] at hj
      push_cast
      nlinarith
  have hUs := hU s le_rfl
  rcases Nat.lt_or_ge j s with hjs | hsj'
  · have hs' : s = j + 1 := by omega
    rw [hlast hs']
    have : (s : ℝ) * inc + jinc ≤ ((s : ℝ) + 1) * inc := by nlinarith
    linarith
  · have hb := hstage s le_rfl hsj' i' hlo (le_min hhi le_rfl)
    have : max (TwRowFourth_X E 𝔪 γ 𝔟 ρ B m g ℰ k ω s (k s) x) (2 / 7) ≤ 2 / 7 + jinc + s * inc :=
      max_le hUs (by have := mul_nonneg (Nat.cast_nonneg s) hinc0; linarith)
    nlinarith

end

end AndersonEdge
