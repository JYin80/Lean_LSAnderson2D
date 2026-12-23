module

public import Anderson2D.Evol.Response

/-!
# Local equations at a branch without gap: rows, forms and analytic matrices

The row bounds (13.10), the forms equation (13.11) and the analytic equations (13.12) for
`Q` and `𝒫^♮` along a branch without gap.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Finite inequalities -/

/-- Weighted Cauchy–Schwarz: `(∑ p r)² ≤ (∑ p q)(∑ p r²/q)` for `p ≥ 0`, `q > 0`. -/
private theorem loc_wcs {ι : Type*} (s : Finset ι) (p q r : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 < q i) :
    (∑ i ∈ s, p i * r i) ^ 2 ≤ (∑ i ∈ s, p i * q i) * ∑ i ∈ s, p i * r i ^ 2 / q i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i * q i))
    (fun i => Real.sqrt (p i / q i) * r i)
  have e1 : ∀ i, Real.sqrt (p i * q i) * (Real.sqrt (p i / q i) * r i) = p i * r i := fun i => by
    rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hp i) (hq i).le)]
    have : p i * q i * (p i / q i) = p i ^ 2 := by
      have := (hq i).ne'
      field_simp
    rw [this, Real.sqrt_sq (hp i)]
  have e2 : ∀ i, Real.sqrt (p i * q i) ^ 2 = p i * q i := fun i =>
    Real.sq_sqrt (mul_nonneg (hp i) (hq i).le)
  have e3 : ∀ i, (Real.sqrt (p i / q i) * r i) ^ 2 = p i * r i ^ 2 / q i := fun i => by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hp i) (hq i).le)]
    ring
  simp only [e1, e2, e3] at h
  exact h

/-- Cauchy–Schwarz for complex sums: `|∑ xy|² ≤ (∑|x|²)(∑|y|²)`. -/
private theorem loc_ccs {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖ ^ 2) * ∑ i ∈ s, ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, x i * y i‖ ≤ ∑ i ∈ s, ‖x i‖ * ‖y i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Weighted Cauchy–Schwarz for complex sums: `|∑ xy|² ≤ (∑|x|²/c)(∑ c|y|²)`. -/
private theorem loc_ccs_w {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖ ^ 2 / c i) * ∑ i ∈ s, c i * ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, x i * y i‖ ≤ ∑ i ∈ s, ‖x i‖ * ‖y i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖x i‖ / Real.sqrt (c i))
    (fun i => Real.sqrt (c i) * ‖y i‖)
  have e1 : ∀ i, ‖x i‖ / Real.sqrt (c i) * (Real.sqrt (c i) * ‖y i‖) = ‖x i‖ * ‖y i‖ :=
    fun i => by
      have := Real.sqrt_pos.2 (hc i)
      field_simp
  have e2 : ∀ i, (‖x i‖ / Real.sqrt (c i)) ^ 2 = ‖x i‖ ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  have e3 : ∀ i, (Real.sqrt (c i) * ‖y i‖) ^ 2 = c i * ‖y i‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i).le]
  simp only [e1, e2, e3] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Cauchy–Schwarz for double sums. -/
private theorem loc_cs_dbl {ι κ : Type*} [Fintype ι] [Fintype κ] (f g : ι → κ → ℝ) :
    (∑ i, ∑ k, f i k * g i k) ^ 2 ≤ (∑ i, ∑ k, f i k ^ 2) * ∑ i, ∑ k, g i k ^ 2 := by
  simp only [← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- `|u + v|² ≤ 2|u|² + 2|v|²`. -/
private theorem loc_sq_add (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- From `S² ≤ t S` with `S ≥ 0` and `t ≥ 0`: `S ≤ t`. -/
private theorem loc_sq_le {S t : ℝ} (hS : 0 ≤ S) (ht : 0 ≤ t) (h : S ^ 2 ≤ t * S) : S ≤ t := by
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0] at h ⊢
    nlinarith
  · nlinarith

/-! ### Operator bounds in counting coordinates -/

/-- `‖AB‖ ≤ ‖A‖‖B‖`. -/
private theorem loc_op_mul {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hA : OpNormLe A s)
    (hB : OpNormLe B t) : OpNormLe (A * B) (s * t) := by
  intro x
  rw [← mulVec_mulVec]
  calc _ ≤ s ^ 2 * ∑ a, ‖(B *ᵥ x) a‖ ^ 2 := hA _
    _ ≤ s ^ 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) := mul_le_mul_of_nonneg_left (hB x) (sq_nonneg s)
    _ = _ := by ring

/-- `‖A + B‖ ≤ 2(‖A‖ + ‖B‖)`. -/
private theorem loc_op_add {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hA : OpNormLe A s) (hB : OpNormLe B t) : OpNormLe (A + B) (2 * (s + t)) := by
  intro x
  rw [add_mulVec]
  have hX : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  calc ∑ a, ‖(A *ᵥ x + B *ᵥ x) a‖ ^ 2 ≤
        ∑ a, (2 * ‖(A *ᵥ x) a‖ ^ 2 + 2 * ‖(B *ᵥ x) a‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => loc_sq_add _ _
    _ = 2 * (∑ a, ‖(A *ᵥ x) a‖ ^ 2) + 2 * ∑ a, ‖(B *ᵥ x) a‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (s ^ 2 * ∑ a, ‖x a‖ ^ 2) + 2 * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) := by
        linarith [hA x, hB x]
    _ ≤ (2 * (s + t)) ^ 2 * ∑ a, ‖x a‖ ^ 2 := by nlinarith [mul_nonneg hs ht]

/-- `‖[v]‖ ≤ ‖v‖_∞`. -/
private theorem loc_op_diag (v : Site l → ℂ) : OpNormLe (diagonal v) (supNorm v) := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  have h : ‖v a‖ ≤ supNorm v := by
    unfold supNorm
    exact le_ciSup (f := fun x => ‖v x‖) (Finite.bddAbove_range _) a
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)

/-- `‖Aᵀ‖ = ‖A‖` (one direction). -/
private theorem loc_op_T {A : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hA : OpNormLe A t) :
    OpNormLe Aᵀ t := by
  intro x
  set y := Aᵀ *ᵥ x with hy
  set S := ∑ a, ‖y a‖ ^ 2 with hS
  set X := ∑ a, ‖x a‖ ^ 2 with hX
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hyS : ∑ a, ‖star y a‖ ^ 2 = S := Finset.sum_congr rfl fun a _ => by
    rw [Pi.star_apply, norm_star]
  have e : (S : ℂ) = ∑ k, x k * (A *ᵥ star y) k := by
    have ey : ∀ a, y a = ∑ k, A k a * x k := fun a => by
      simp only [hy, mulVec, dotProduct, transpose_apply]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm, hS]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.conj_mul', ey a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.star_apply, ey a, Complex.star_def]
    ring
  have h1 : S ≤ ∑ k, ‖x k‖ * ‖(A *ᵥ star y) k‖ := by
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg hS0] at this
    rw [this]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
  have h2 : S ^ 2 ≤ X * (t ^ 2 * S) := by
    calc S ^ 2 ≤ (∑ k, ‖x k‖ * ‖(A *ᵥ star y) k‖) ^ 2 := pow_le_pow_left₀ hS0 h1 2
      _ ≤ X * ∑ k, ‖(A *ᵥ star y) k‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ X * (t ^ 2 * S) := by
        rw [← hyS]
        exact mul_le_mul_of_nonneg_left (hA _) hX0
  have h3 : S ^ 2 ≤ (t ^ 2 * X) * S := by nlinarith
  exact loc_sq_le hS0 (mul_nonneg (sq_nonneg t) hX0) h3

/-- The Schur test with weights `w`. -/
private theorem loc_schur {T : Matrix (Site l) (Site l) ℂ} (S : Site l → Site l → ℝ)
    (w : Site l → ℝ) (t : ℝ) (hw : ∀ a, 0 < w a) (hT : ∀ a b, ‖T a b‖ ≤ S a b)
    (hrow : ∀ a, ∑ b, S a b * w b ≤ t * w a) (hcol : ∀ b, ∑ a, S a b * w a ≤ t * w b) :
    OpNormLe T t := by
  intro x
  have hS0 : ∀ a b, 0 ≤ S a b := fun a b => (norm_nonneg _).trans (hT a b)
  have ht : 0 ≤ t := by
    have h0 : 0 ≤ ∑ b, S 0 b * w b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hS0 0 b) (hw b).le
    by_contra hneg
    push Not at hneg
    have := hrow 0
    nlinarith [hw 0]
  have h1 : ∀ a, ‖(T *ᵥ x) a‖ ^ 2 ≤ t * w a * ∑ b, S a b * ‖x b‖ ^ 2 / w b := fun a => by
    have e : ‖(T *ᵥ x) a‖ ≤ ∑ b, S a b * ‖x b‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hT a b) (norm_nonneg _))
    calc _ ≤ (∑ b, S a b * ‖x b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e 2
      _ ≤ (∑ b, S a b * w b) * ∑ b, S a b * ‖x b‖ ^ 2 / w b :=
        loc_wcs _ _ _ _ (hS0 a) hw
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow a)
        (Finset.sum_nonneg fun b _ => div_nonneg (mul_nonneg (hS0 a b) (sq_nonneg _)) (hw b).le)
  calc ∑ a, ‖(T *ᵥ x) a‖ ^ 2 ≤ ∑ a, t * w a * ∑ b, S a b * ‖x b‖ ^ 2 / w b :=
        Finset.sum_le_sum fun a _ => h1 a
    _ = t * ∑ b, (‖x b‖ ^ 2 / w b) * ∑ a, S a b * w a := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    _ ≤ t * ∑ b, (‖x b‖ ^ 2 / w b) * (t * w b) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (hcol b) (div_nonneg (sq_nonneg _) (hw b).le)) ht
    _ = t ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have := (hw b).ne'
        field_simp

/-- A bracket `∑ⱼ Aⱼᴴ Aⱼ` is bounded by its quadratic form. -/
private theorem loc_bracket {ι : Type*} [Fintype ι] (A : ι → Matrix (Site l) (Site l) ℂ)
    (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ x : Site l → ℂ, ∑ j, ∑ a, ‖(A j *ᵥ x) a‖ ^ 2 ≤ t * ∑ a, ‖x a‖ ^ 2) :
    OpNormLe (∑ j, (A j)ᴴ * A j) t := by
  intro x
  set y := (∑ j, (A j)ᴴ * A j) *ᵥ x with hy
  set S := ∑ a, ‖y a‖ ^ 2 with hS
  set X := ∑ a, ‖x a‖ ^ 2 with hX
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun a _ => sq_nonneg _
  have e : (S : ℂ) = ∑ j, ∑ a, star ((A j *ᵥ y) a) * (A j *ᵥ x) a := by
    have e1 : (S : ℂ) = star y ⬝ᵥ y := by
      rw [hS]
      push_cast
      exact Finset.sum_congr rfl fun a _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    rw [e1]
    conv_lhs => arg 2; rw [hy, sum_mulVec]
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    rfl
  have h1 : S ≤ ∑ j, ∑ a, ‖(A j *ᵥ y) a‖ * ‖(A j *ᵥ x) a‖ := by
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg hS0] at this
    rw [this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [norm_mul, norm_star]
  have h2 : S ^ 2 ≤ (t * S) * (t * X) := by
    calc S ^ 2 ≤ (∑ j, ∑ a, ‖(A j *ᵥ y) a‖ * ‖(A j *ᵥ x) a‖) ^ 2 := pow_le_pow_left₀ hS0 h1 2
      _ ≤ (∑ j, ∑ a, ‖(A j *ᵥ y) a‖ ^ 2) * ∑ j, ∑ a, ‖(A j *ᵥ x) a‖ ^ 2 := loc_cs_dbl _ _
      _ ≤ (t * S) * (t * X) := mul_le_mul (h y) (h x)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg ht hS0)
  have h3 : S ^ 2 ≤ (t ^ 2 * X) * S := by nlinarith
  exact loc_sq_le hS0 (mul_nonneg (sq_nonneg t) hX0) h3

/-- For symmetric `Aⱼ`, the bracket `∑ⱼ Aⱼ Aⱼᴴ` has the same quadratic bound. -/
private theorem loc_bracket' {ι : Type*} [Fintype ι] (A : ι → Matrix (Site l) (Site l) ℂ)
    (t : ℝ) (ht : 0 ≤ t) (hsym : ∀ j a b, A j b a = A j a b)
    (h : ∀ x : Site l → ℂ, ∑ j, ∑ a, ‖(A j *ᵥ x) a‖ ^ 2 ≤ t * ∑ a, ‖x a‖ ^ 2) :
    OpNormLe (∑ j, A j * (A j)ᴴ) t := by
  have e : ∑ j, A j * (A j)ᴴ = ∑ j, ((A j)ᴴ)ᴴ * (A j)ᴴ := by simp only [conjTranspose_conjTranspose]
  rw [e]
  refine loc_bracket _ t ht fun x => ?_
  have hx : ∀ j a, ‖((A j)ᴴ *ᵥ x) a‖ = ‖(A j *ᵥ star x) a‖ := fun j a => by
    have : ((A j)ᴴ *ᵥ x) a = star ((A j *ᵥ star x) a) := by
      simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', Pi.star_apply,
        star_star, hsym j]
    rw [this, norm_star]
  simp only [hx]
  have := h (star x)
  simpa only [Pi.star_apply, norm_star] using this

/-! ### White covariance of `𝒮Z` -/

/-- `ξ(j)_k = 𝒮_kj/√(𝔪c_j)`. -/
private theorem loc_xi_apply (d : RespData l) (j k : Site l) :
    d.ξ j k = d.S k j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
  simp only [RespData.ξ, RespData.Zdir, mulVec, dotProduct, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The noise `Z` is white with variance `1/𝔪` in `L²(c)`: under `‖𝒮‖_{L²(c)} ≤ C₀`,
`∑ⱼ|∑ₖ ρₖ ξ(j)ₖ|² ≤ C₀²𝔪⁻¹∑ₖ|ρₖ|²/cₖ`. -/
private theorem loc_white (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a) {C₀ : ℝ}
    (hS : L2cLe d.mass d.S C₀) (ρ : Site l → ℂ) :
    ∑ j, ‖∑ k, ρ k * d.ξ j k‖ ^ 2 ≤ C₀ ^ 2 / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k := by
  set τ : Site l → ℂ := fun j => ∑ k, ρ k * d.S k j with hτ
  set T := ∑ j, ‖τ j‖ ^ 2 / d.mass j with hT
  set R := ∑ k, ‖ρ k‖ ^ 2 / d.mass k with hR
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hL : ∑ j, ‖∑ k, ρ k * d.ξ j k‖ ^ 2 = T / d.m := by
    rw [hT, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∑ k, ρ k * d.ξ j k = τ j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
      rw [hτ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [loc_xi_apply]; ring
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (mul_pos hm (hc j)).le]
    field_simp
  set g : Site l → ℂ := fun j => star (τ j) / (d.mass j : ℂ) with hg
  have hgT : ∑ j, d.mass j * ‖g j‖ ^ 2 = T := Finset.sum_congr rfl fun j _ => by
    rw [hg, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (hc j).le]
    have := (hc j).ne'
    field_simp
  have e : (T : ℂ) = ∑ k, ρ k * (d.S *ᵥ g) k := by
    have e1 : (T : ℂ) = ∑ j, τ j * g j := by
      rw [hT]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hg, Complex.star_def, mul_div_assoc', Complex.mul_conj']
    rw [e1]
    simp only [hτ, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : T ^ 2 ≤ R * (C₀ ^ 2 * T) := by
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg hT0] at this
    rw [show T ^ 2 = ‖∑ k, ρ k * (d.S *ᵥ g) k‖ ^ 2 by rw [← this]]
    calc _ ≤ R * ∑ k, d.mass k * ‖(d.S *ᵥ g) k‖ ^ 2 := loc_ccs_w _ _ hc _ _
      _ ≤ R * (C₀ ^ 2 * T) := by
        rw [← hgT]
        exact mul_le_mul_of_nonneg_left (hS g) hR0
  have h2 : T ≤ C₀ ^ 2 * R := loc_sq_le hT0 (by positivity) (by nlinarith)
  rw [hL, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm]
  linarith

/-! ### Noise and generator calculus -/

open Filter Topology

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem loc_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem loc_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

omit [NeZero l] in
/-- The noise of a constant vanishes. -/
private theorem loc_nz_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) (j : Site l) :
    noiseCoef γ (fun _ => c) p j = 0 := by
  simp [noiseCoef]

/-- The generator of a constant vanishes. -/
private theorem loc_gen_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun _ => c) p = 0 := by
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise is additive. -/
private theorem loc_nz_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (j : Site l) :
    noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j := by
  simp only [noiseCoef]
  rw [fderiv_fun_add ((loc_sZ hF).differentiableAt (by norm_num))
    ((loc_sZ hG).differentiableAt (by norm_num))]
  simp [mul_add]

/-- The generator is additive. -/
private theorem loc_gen_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  simp only [gen]
  rw [deriv_fun_add (loc_sS hF) (loc_sS hG),
    show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
      from rfl, iteratedFDeriv_add_apply (loc_sZ hF) (loc_sZ hG)]
  simp only [add_apply, Finset.sum_add_distrib]
  ring

/-- The noise of a finite sum. -/
private theorem loc_nz_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) (j : Site l) :
    noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using loc_nz_const γ 0 p j
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [loc_nz_add γ (hF i) (ContDiffAt.sum fun k _ => hF k) j, ih]

/-- The generator of a finite sum. -/
private theorem loc_gen_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using loc_gen_const γ 0 p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [loc_gen_add γ (hF i) (ContDiffAt.sum fun k _ => hF k), ih]

/-- The noise commutes with a real-linear map. -/
private theorem loc_nz_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  simp only [noiseCoef]
  have hd := (loc_sZ hF).differentiableAt (by norm_num)
  have h := (L.hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]

/-- The generator commutes with a real-linear map. -/
private theorem loc_gen_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => L (F p')) p = L (gen γ F p) := by
  simp only [gen]
  have h1 := (L.hasFDerivAt.comp_hasDerivAt p.2 (loc_sS hF).hasDerivAt).deriv
  simp only [Function.comp_def] at h1
  have h2 := L.iteratedFDeriv_comp_left (loc_sZ hF) (i := 2) le_rfl
  simp only [Function.comp_def] at h2
  rw [h1, h2]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rw [map_add, ← Complex.real_smul, ← Complex.real_smul, L.map_smul, map_sum]

omit [NeZero l] in
/-- The noise only depends on the germ at `p`. -/
private theorem loc_nz_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) (j : Site l) : noiseCoef γ F p j = noiseCoef γ G p j := by
  have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using this.tendsto p.1
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := h.comp_tendsto ht
  simp only [noiseCoef, hZ.fderiv_eq]

/-- The generator only depends on the germ at `p`. -/
private theorem loc_gen_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) : gen γ F p = gen γ G p := by
  have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using this.tendsto p.1
  have hs : Tendsto (fun s : ℝ => (p.1, s)) (𝓝 p.2) (𝓝 p) := by
    have : Continuous (fun s : ℝ => (p.1, s)) := by fun_prop
    simpa using this.tendsto p.2
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := h.comp_tendsto ht
  have hS : (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => G (p.1, s) := h.comp_tendsto hs
  simp only [gen, hS.deriv_eq, (hZ.iteratedFDeriv ℝ 2).eq_of_nhds]

/-- The noise of a real multiple. -/
private theorem loc_nz_rsmul (γ r : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => (r : ℂ) * F p') p j = (r : ℂ) * noiseCoef γ F p j := by
  have h := loc_nz_clm γ (r • ContinuousLinearMap.id ℝ ℂ) hF j
  simpa [Complex.real_smul] using h

/-- The generator of a real multiple. -/
private theorem loc_gen_rsmul (γ r : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    gen γ (fun p' => (r : ℂ) * F p') p = (r : ℂ) * gen γ F p := by
  have h := loc_gen_clm γ (r • ContinuousLinearMap.id ℝ ℂ) hF
  simpa [Complex.real_smul] using h

/-- The noise of a difference. -/
private theorem loc_nz_sub (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (j : Site l) :
    noiseCoef γ (fun p' => F p' - G p') p j = noiseCoef γ F p j - noiseCoef γ G p j := by
  have e : (fun p' => F p' - G p') = fun p' => F p' + ((-1 : ℝ) : ℂ) * G p' := by
    funext p'
    push_cast
    ring
  rw [e, loc_nz_add γ hF (contDiffAt_const.mul hG), loc_nz_rsmul γ (-1) hG]
  push_cast
  ring

/-- The generator of a difference. -/
private theorem loc_gen_sub (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    gen γ (fun p' => F p' - G p') p = gen γ F p - gen γ G p := by
  have e : (fun p' => F p' - G p') = fun p' => F p' + ((-1 : ℝ) : ℂ) * G p' := by
    funext p'
    push_cast
    ring
  rw [e, loc_gen_add γ hF (contDiffAt_const.mul hG), loc_gen_rsmul γ (-1) hG]
  push_cast
  ring

/-- The product rule for `F·σ(F)` with `σ` real-linear. -/
private theorem loc_prod_clm {γ : ℝ} (hγ : 0 < γ) (σ : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => F p' * σ (F p')) p j =
      noiseCoef γ F p j * σ (F p) + F p * σ (noiseCoef γ F p j)) ∧
    gen γ (fun p' => F p' * σ (F p')) p =
      gen γ F p * σ (F p) + F p * σ (gen γ F p) +
        ∑ j, noiseCoef γ F p j * σ (noiseCoef γ F p j) := by
  have hσ : ContDiffAt ℝ 2 (fun p' => σ (F p')) p := σ.contDiff.contDiffAt.comp p hF
  have P := gen_prod_rule hγ hF hσ
  refine ⟨fun j => ?_, ?_⟩
  · rw [P.1 j, loc_nz_clm γ σ hF j]
  · rw [P.2, loc_gen_clm γ σ hF]
    simp only [loc_nz_clm γ σ hF]

/-! ### Ward identities in the units of §13 -/

/-- The squared `ℓ²` norm of `v` is the pairing of `v̄` with `v`. -/
private theorem loc_star_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- A matrix with `M − Mᴴ = 2i Mᴴ M` is a contraction of `ℓ²`. -/
private theorem loc_opNormLe_one {M : Matrix (Site l) (Site l) ℂ}
    (h : M - Mᴴ = (2 * Complex.I) • (Mᴴ * M)) : OpNormLe M 1 := by
  intro x
  set S := ∑ a, ‖(M *ᵥ x) a‖ ^ 2 with hS
  set T := ∑ a, ‖x a‖ ^ 2 with hT
  set z := star x ⬝ᵥ (M *ᵥ x) with hz
  have hSz : (S : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
    rw [hS, ← loc_star_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have hadj : star x ⬝ᵥ (Mᴴ *ᵥ x) = star z := by
    rw [hz, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
  have him : S = z.im := by
    have e : (2 * Complex.I) * (S : ℂ) = z - star z := by
      rw [hSz, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← h, sub_mulVec,
        dotProduct_sub, hadj]
    have e' := congrArg Complex.im e
    simp [Complex.mul_im] at e'
    linarith
  have hzle : z.im ≤ ∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖ := by
    refine (Complex.im_le_norm z).trans ((norm_sum_le _ _).trans_eq ?_)
    exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, Pi.star_apply, norm_star]
  have hCS : (∑ a, ‖x a‖ * ‖(M *ᵥ x) a‖) ^ 2 ≤ T * S :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hSS : S ^ 2 ≤ T * S := (pow_le_pow_left₀ hS0 (him.le.trans hzle) 2).trans hCS
  rw [one_pow, one_mul]
  exact loc_sq_le hS0 hT0 hSS

/-- The Ward identities at a positive root of a real symmetric `H` with no gap: `c > 0`, `C`
symmetric and a contraction of `ℓ²`, `|(CCᴴ)_ab| ≤ |C_ab|` and `∑_b|C_ab|² = 𝔪c_a`
((5.11)). -/
private theorem loc_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a, 0 < d.mass a) ∧ (∀ a b, d.C b a = d.C a b) ∧ OpNormLe d.C 1 ∧
      (∀ a b, ‖(d.C * d.Cᴴ) a b‖ ≤ ‖d.C a b‖) ∧ (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 x z
  have hsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    simp only [RespData.C, of_apply, hGsym a b]
    ring
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, hnormal⟩ := hW
  have hcomm : d.Cᴴ * d.C = d.C * d.Cᴴ := hnormal.star_comm_self.eq
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hskew' : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) := by rw [← hcomm]; exact hskew
  have hdiag : ∀ a, (d.C a a).im = d.m * d.mass a := fun a => by
    have hGa : d.G a a = d.ν a := by
      rw [hG]
      exact (hν.2.1 a).symm
    have hsq : (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y a) : ℂ) = (d.y a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
    have hCa : d.C a a = ((d.β * d.y a : ℝ) : ℂ) * d.ν a := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν a * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y a * d.y a = d.m * (d.h * d.y a ^ 2)
    rw [← mul_assoc, hmh]
    ring
  have hCC : ∀ a b, ‖(d.C * d.Cᴴ) a b‖ ≤ ‖d.C a b‖ := fun a b => by
    have e := congrFun (congrFun hskew' a) b
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, hsym a b, smul_eq_mul] at e
    have h2 : ‖(2 * Complex.I) * (d.C * d.Cᴴ) a b‖ = 2 * ‖(d.C * d.Cᴴ) a b‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
    have h3 : ‖d.C a b - star (d.C a b)‖ ≤ 2 * ‖d.C a b‖ := by
      calc _ ≤ ‖d.C a b‖ + ‖star (d.C a b)‖ := norm_sub_le _ _
        _ = 2 * ‖d.C a b‖ := by rw [norm_star]; ring
    rw [e, h2] at h3
    linarith
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e := congrFun (congrFun hskew' a) a
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul,
      Matrix.mul_apply] at e
    have e2 : ∑ b, d.C a b * d.Cᴴ b a = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    rw [e2] at e
    generalize (∑ b, ‖d.C a b‖ ^ 2) = r at e ⊢
    have e3 := congrArg Complex.im e
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im] at e3
    simp [Complex.mul_im] at e3
    rw [← hdiag a]
    linarith
  exact ⟨hmass, hsym, loc_opNormLe_one hskew, hCC, hrow⟩

/-- The rows of `J₀`: `∑_b |C_ab|⁴/c_b ≤ 𝔪²c_a²J₀` ((5.10)). -/
private theorem loc_Jrow (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (a : Site l) : ∑ b, ‖d.C a b‖ ^ 4 / d.mass b ≤ d.m ^ 2 * d.mass a ^ 2 * d.J 0 := by
  have hterm : ∀ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 =
      ‖d.C a b‖ ^ 4 / d.mass b / (d.m ^ 2 * d.mass a ^ 2) := fun b => by
    have := (hc a).ne'
    have := (hc b).ne'
    have := hm.ne'
    rw [RespData.D, mul_zero, pow_zero, mul_one]
    field_simp
  have hJ : ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 ≤ d.J 0 :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_div] at hJ
  have hpos : 0 < d.m ^ 2 * d.mass a ^ 2 := by
    have := hc a
    positivity
  rw [div_le_iff₀ hpos] at hJ
  linarith

/-! ### The branch in the units of §13 -/

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem loc_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • R) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil R E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- At a state of a branch, the §13 data are those of a positive root of `YH`, `YE`. -/
private theorem loc_root {E γ Y : ℝ} (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p' : (Site l → ℝ) × ℝ}
    (hp' : p' ∈ U) :
    ((Y : ℂ) • respHam p'.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam p'.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
        (branchCl E γ Y ν p').ν ∧
      (branchCl E γ Y ν p').G = (fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E)
        (branchCl E γ Y ν p').β (branchCl E γ Y ν p').ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hν.2.2 p' hp'
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
      (branchCl E γ Y ν p').ν = (Y : ℂ) • fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p') :=
    loc_pencil Y E _ hY.ne' _ _
  have hinv : (fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
      (branchCl E γ Y ν p').ν)⁻¹ = (branchCl E γ Y ν p').G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(gen_herm _).smul (Complex.conj_ofReal Y), fun x z => ?_, ⟨?_, fun x => ?_, fun x => ?_⟩,
    hinv.symm⟩
  · simp [Complex.mul_im, gen_real p'.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν p' x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p'.1) E (remVar γ p'.2)
      (ν p'))⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν p' x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- The data of §13 and of the branch at a state agree in `C`, `𝒬` and `𝔪c`; `y` and `c`
scale by `Y`. -/
private theorem loc_units0 {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (branchCl E γ Y ν p').C = (branchData (1 / γ) E γ ν p').C ∧
      (branchCl E γ Y ν p').Qd = (branchData (1 / γ) E γ ν p').Qd ∧
      (∀ a, (branchCl E γ Y ν p').m * (branchCl E γ Y ν p').mass a =
        (branchData (1 / γ) E γ ν p').m * (branchData (1 / γ) E γ ν p').mass a) ∧
      (∀ a, (branchCl E γ Y ν p').y a = (branchData (1 / γ) E γ ν p').y a / Y) ∧
      (∀ a, (branchCl E γ Y ν p').mass a = Y * (branchData (1 / γ) E γ ν p').mass a) := by
  have hY0 : Y ≠ 0 := hY.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hy : ∀ a, (branchCl E γ Y ν p').y a = (branchData (1 / γ) E γ ν p').y a / Y := fun a => by
    simp only [RespData.y, branchCl, clData, branchData, Complex.div_ofReal_im]
  have hs : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY.le
  have hs0 : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.2 hY).ne'
  refine ⟨?_, ?_, fun a => ?_, hy, fun a => ?_⟩
  · ext a b
    simp only [RespData.C, of_apply, hy, Real.sqrt_div' _ hY.le]
    simp only [branchCl, clData, branchData, Matrix.smul_apply, smul_eq_mul, RespData.y]
    push_cast
    have hs' : (Real.sqrt Y : ℂ) ^ 2 = (Y : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, hs]
    have hs0' : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    field_simp
    rw [hs']
    ring
  · ext a b
    simp only [RespData.Qd, of_apply, hy]
    simp only [branchCl, clData, branchData, Matrix.smul_apply, smul_eq_mul, RespData.y]
    rw [div_div_div_cancel_right₀ hY0]
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    push_cast
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [branchCl, clData, branchData, RespData.y]
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [branchCl, clData, branchData, RespData.y]
    field_simp

/-- The noise, drift and coefficient data of (5.12) are unit free. -/
private theorem loc_units {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (branchCl E γ Y ν p').Zdir = (branchData (1 / γ) E γ ν p').Zdir ∧
      (branchCl E γ Y ν p').S = (branchData (1 / γ) E γ ν p').S ∧
      (branchCl E γ Y ν p').u = (branchData (1 / γ) E γ ν p').u ∧
      (branchCl E γ Y ν p').ξ = (branchData (1 / γ) E γ ν p').ξ ∧
      (branchCl E γ Y ν p').Nxi = (branchData (1 / γ) E γ ν p').Nxi ∧
      (branchCl E γ Y ν p').B = (branchData (1 / γ) E γ ν p').B ∧
      (branchCl E γ Y ν p').v = (branchData (1 / γ) E γ ν p').v ∧
      (branchCl E γ Y ν p').Vc = (branchData (1 / γ) E γ ν p').Vc := by
  obtain ⟨hC, hQ, hM, -, -⟩ := loc_units0 (E := E) hγ hY ν p'
  have hZ : (branchCl E γ Y ν p').Zdir = (branchData (1 / γ) E γ ν p').Zdir := by
    funext j a
    simp only [RespData.Zdir, hM]
  have hS : (branchCl E γ Y ν p').S = (branchData (1 / γ) E γ ν p').S := by
    simp only [RespData.S, hQ]
  have hu : (branchCl E γ Y ν p').u = (branchData (1 / γ) E γ ν p').u := by
    funext j
    simp only [RespData.u, hS, hQ, hZ]
  have hξ : (branchCl E γ Y ν p').ξ = (branchData (1 / γ) E γ ν p').ξ := by
    funext j
    simp only [RespData.ξ, hS, hZ]
  have hN : (branchCl E γ Y ν p').Nxi = (branchData (1 / γ) E γ ν p').Nxi := by
    funext j
    simp only [RespData.Nxi, hC, hξ]
  have hB : (branchCl E γ Y ν p').B = (branchData (1 / γ) E γ ν p').B := by
    simp only [RespData.B, hu, hC, hZ]
  have hv : (branchCl E γ Y ν p').v = (branchData (1 / γ) E γ ν p').v := by
    have hg : (branchCl E γ Y ν p').gd = (branchData (1 / γ) E γ ν p').gd := by
      funext a
      simp only [RespData.gd, hC, hB, hM]
    simp only [RespData.v, hS, hg]
  have hV : (branchCl E γ Y ν p').Vc = (branchData (1 / γ) E γ ν p').Vc := by
    simp only [RespData.Vc, hv, hB]
  exact ⟨hZ, hS, hu, hξ, hN, hB, hv, hV⟩

/-! ### Smoothness along a branch -/

section Smooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The pencil of a state is the hopping part plus a diagonal. -/
private theorem loc_pencil0 (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The entries of a branch are `C²` at a state of `U`. -/
private theorem loc_nu_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => ν p' x) p :=
  (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) x).of_le (by norm_num)

/-- The entries of the resolvent of a branch are `C²` at a state of `U`. -/
private theorem loc_G_smooth {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (branchData (1 / γ) E γ ν p').G a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * ν p' x with hw
  have hν' : ContDiffAt ℝ 2 ν p := (hν.2.1.contDiffAt (hν.1.mem_nhds hp)).of_le (by norm_num)
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (contDiffAt_pi.1 hν' x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) := by
    have := (hν.2.2 p hp).1
    rw [loc_pencil0] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (branchData (1 / γ) E γ ν p').G a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    rw [Function.comp_apply, Function.comp_apply]
    change (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ a b = _
    rw [loc_pencil0]
    simp [D, w, A, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end Smooth

omit [NeZero l] in
/-- The square root is `C²` at a positive point. -/
private theorem loc_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  refine h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => ?_)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- `remVar γ s` as a complex function of the state is `C²`. -/
private theorem loc_rv_smooth (γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
  (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt

/-- The §13 data along a branch are `C²` at a state of `U`: `C_ab`, `G_ab`, `y_a` and `β`. -/
private theorem loc_smooth {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    (∀ a b, ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').C a b) p) ∧
      (∀ a b, ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').G a b) p) ∧
      (∀ a, ContDiffAt ℝ 2 (fun p' => (((branchCl E γ Y ν p').y a : ℝ) : ℂ)) p) ∧
      ContDiffAt ℝ 2 (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) p := by
  have hy := (hν.2.2 p hp).2.2
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((loc_sqrt_smooth (hy x)).comp p
        (Complex.imCLM.contDiff.contDiffAt.comp p (loc_nu_smooth hν hp x)))
  refine ⟨fun a b => ?_, fun a b => ?_, fun a => ?_, ?_⟩
  · have hfun : (fun p' => (branchCl E γ Y ν p').C a b) = fun p' =>
        ((remVar γ p'.2 : ℝ) : ℂ) * ((Real.sqrt (ν p' a).im : ℝ) : ℂ) *
          (branchData (1 / γ) E γ ν p').G a b * ((Real.sqrt (ν p' b).im : ℝ) : ℂ) := by
      funext p'
      rw [(loc_units0 hγ hY ν p').1]
      rfl
    rw [hfun]
    exact (((loc_rv_smooth γ p).mul (hSs a)).mul (loc_G_smooth hν hp a b)).mul (hSs b)
  · have hfun : (fun p' => (branchCl E γ Y ν p').G a b) = fun p' =>
        ((Y⁻¹ : ℝ) : ℂ) * (branchData (1 / γ) E γ ν p').G a b := rfl
    rw [hfun]
    exact contDiffAt_const.mul (loc_G_smooth hν hp a b)
  · have hfun : (fun p' => (((branchCl E γ Y ν p').y a : ℝ) : ℂ)) = fun p' =>
        Complex.ofRealCLM (Complex.imCLM (((Y⁻¹ : ℝ) : ℂ) * ν p' a)) := by
      funext p'
      simp only [RespData.y, branchCl, clData, Complex.ofRealCLM_apply, Complex.imCLM_apply]
      congr 1
      rw [div_eq_inv_mul, Complex.ofReal_inv]
    rw [hfun]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p (Complex.imCLM.contDiff.contDiffAt.comp p
      (contDiffAt_const.mul (loc_nu_smooth hν hp a)))
  · have hfun : (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) = fun p' =>
        ((Y ^ 2 : ℝ) : ℂ) * ((remVar γ p'.2 : ℝ) : ℂ) := by
      funext p'
      simp only [branchCl, clData]
      push_cast
      ring
    rw [hfun]
    exact contDiffAt_const.mul (loc_rv_smooth γ p)

/-- (13.2) in the units of §13 at a state of `BranchState`: the noise and drift of `y_a`, `β`
and `C_ab`. -/
private theorem loc_resp {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) (j x z : Site l) :
    noiseCoef γ (fun p' => (((branchCl E γ Y ν p').y x : ℝ) : ℂ)) p j =
        (((branchCl E γ Y ν p).y x * ((branchCl E γ Y ν p).u j x).im : ℝ) : ℂ) ∧
      gen γ (fun p' => (((branchCl E γ Y ν p').y x : ℝ) : ℂ)) p =
        (((branchCl E γ Y ν p).y x * ((branchCl E γ Y ν p).v x).im : ℝ) : ℂ) ∧
      noiseCoef γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) p j = 0 ∧
      gen γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) p =
        -(((branchCl E γ Y ν p).β : ℝ) : ℂ) ∧
      noiseCoef γ (fun p' => (branchCl E γ Y ν p').C x z) p j =
        (branchCl E γ Y ν p).Nxi j x z + ((((branchCl E γ Y ν p).u j x).im +
          ((branchCl E γ Y ν p).u j z).im) / 2 : ℝ) * (branchCl E γ Y ν p).C x z ∧
      gen γ (fun p' => (branchCl E γ Y ν p').C x z) p =
        -(branchCl E γ Y ν p).C x z +
          ((branchCl E γ Y ν p).C * (branchCl E γ Y ν p).Vc * (branchCl E γ Y ν p).C) x z +
          ((((branchCl E γ Y ν p).v x).im + ((branchCl E γ Y ν p).v z).im) / 2 -
            (∑ i, (((branchCl E γ Y ν p).u i x).im -
              ((branchCl E γ Y ν p).u i z).im) ^ 2) / 8 : ℝ) * (branchCl E γ Y ν p).C x z +
          (∑ i, (((((branchCl E γ Y ν p).u i x).im + ((branchCl E γ Y ν p).u i z).im : ℝ) :
            ℂ) * (branchCl E γ Y ν p).Nxi i x z)) / 2 := by
  obtain ⟨hγ, hY, -, hν, hp, hinv, -⟩ := hst
  obtain ⟨hC, hQ, -, hy, -⟩ := loc_units0 (E := E) hγ hY ν p
  obtain ⟨-, -, hu, -, hN, -, hv, hV⟩ := loc_units (E := E) hγ hY ν p
  have hinv' : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det := by
    rw [← hQ]
    exact hinv.1
  have R := branch_response hγ hν hp hinv' j x z
  have hνs := loc_nu_smooth hν hp x
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (Y⁻¹ • Complex.imCLM) with hL
  have hLz : ∀ w : ℂ, L w = ((Y⁻¹ * w.im : ℝ) : ℂ) := fun w => by
    simp [hL]
  have hyfun : (fun p' => (((branchCl E γ Y ν p').y x : ℝ) : ℂ)) = fun p' => L (ν p' x) := by
    funext p'
    rw [hLz]
    simp only [RespData.y, branchCl, clData, Complex.div_ofReal_im]
    rw [div_eq_inv_mul]
  have hyx : (branchCl E γ Y ν p).y x = (branchData (1 / γ) E γ ν p).y x / Y := hy x
  have hY0 : Y ≠ 0 := hY.ne'
  have hβfun : (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) = fun p' =>
      ((Y ^ 2 * remVar γ p'.2 : ℝ) : ℂ) := rfl
  have hCfun : (fun p' => (branchCl E γ Y ν p').C x z) = fun p' =>
      (branchData (1 / γ) E γ ν p').C x z := by
    funext p'
    rw [(loc_units0 hγ hY ν p').1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyfun, loc_nz_clm γ L hνs, R.1, hLz, hyx, hu]
    congr 1
    rw [Complex.im_ofReal_mul]
    field_simp
  · rw [hyfun, loc_gen_clm γ L hνs, R.2.1, hLz, hyx, hv]
    congr 1
    rw [Complex.im_ofReal_mul]
    field_simp
  · rw [hβfun]
    simp [noiseCoef]
  · have hr : HasDerivAt (fun s => Y ^ 2 * remVar γ s) (-(Y ^ 2 * remVar γ p.2)) p.2 := by
      have := (((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ).const_mul
        (Y ^ 2)
      convert this using 1
      · simp only [remVar, Function.comp_def]
      · simp only [remVar]
        ring
    rw [hβfun]
    simp only [gen, hr.ofReal_comp.deriv, iteratedFDeriv_const_of_ne two_ne_zero]
    simp [branchCl, clData]
  · rw [hCfun, R.2.2.1, hC, hu, hN]
  · rw [hCfun, R.2.2.2, hC, hu, hN, hv, hV]

/-! ### The deterministic inputs at a state -/

/-- `‖w‖_{4,c}⁴ = ∑ |w|⁴/c` for `c ≥ 0`. -/
private theorem loc_w4 {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (w : Site l → ℂ) :
    wNorm 4 c w ^ 4 = ∑ a, ‖w a‖ ^ 4 / c a := by
  have e : wNorm 4 c w = (∑ a, ‖w a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, inv_mul_eq_div]
  have hS : 0 ≤ ∑ a, ‖w a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a)
  rw [e, ← Real.rpow_mul_natCast hS]
  norm_num

/-- `‖x‖_{2,c} = (∑ |x|²)^{1/2}`. -/
private theorem loc_w2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]

/-- The deterministic inputs at a state of `BranchState`, `ε = J₀/𝔪`: Ward identities ((5.11)),
the inverse cap, `E_s|u_x|² ≲ ε` and `‖B‖ ≲ √ε` ((13.9)), the first clause of (13.8) and the
rows of `J₀`. -/
private theorem loc_facts (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ CW : ℝ, 0 < CW ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState E γ Y a C₀ 𝔟 ν U p →
    0 < (branchCl E γ Y ν p).m ∧ (∀ x, 0 < (branchCl E γ Y ν p).mass x) ∧
      (∀ x z, (branchCl E γ Y ν p).C z x = (branchCl E γ Y ν p).C x z) ∧
      OpNormLe (branchCl E γ Y ν p).C 1 ∧
      (∀ x z, ‖((branchCl E γ Y ν p).C * (branchCl E γ Y ν p).Cᴴ) x z‖ ≤
        ‖(branchCl E γ Y ν p).C x z‖) ∧
      (∀ x, ∑ z, ‖(branchCl E γ Y ν p).C x z‖ ^ 2 =
        (branchCl E γ Y ν p).m * (branchCl E γ Y ν p).mass x) ∧
      IsUnit (1 - (branchCl E γ Y ν p).Qd).det ∧
      L2cLe (branchCl E γ Y ν p).mass (branchCl E γ Y ν p).S C₀ ∧
      (∀ x, ∑ j, ‖(branchCl E γ Y ν p).u j x‖ ^ 2 ≤
        CW * ((branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m)) ∧
      OpNormLe (branchCl E γ Y ν p).B
        (CW * Real.sqrt ((branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m)) ∧
      (∀ q : Site l → ℂ, ∑ k, ‖((branchCl E γ Y ν p).C *ᵥ q) k‖ ^ 4 /
          (branchCl E γ Y ν p).mass k ≤ 2 * (branchCl E γ Y ν p).m *
          ((branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m) ^ (1 / 3 : ℝ) *
          (∑ k, ‖q k‖ ^ 2) ^ 2) ∧
      (∀ x, ∑ z, ‖(branchCl E γ Y ν p).C x z‖ ^ 4 / (branchCl E γ Y ν p).mass z ≤
        (branchCl E γ Y ν p).m ^ 2 * (branchCl E γ Y ν p).mass x ^ 2 *
          (branchCl E γ Y ν p).J 0) ∧
      0 ≤ (branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m := by
  obtain ⟨CW, hCW, hW⟩ := warm_inverse C₀ a hC₀ ha
  obtain ⟨CM, -, hM⟩ := cl_mixed
  refine ⟨CW, hCW, ?_⟩
  intro l _ E γ Y 𝔟 ν U p hst
  obtain ⟨hγ, hY, h𝔟, hν, hp, hinv, hsize⟩ := hst
  obtain ⟨hH, hHr, hroot, hG⟩ := loc_root hY hν hp
  set d := branchCl E γ Y ν p with hd
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨hc, hsym, hop, hCC, hrow⟩ := loc_ward hH hHr d hm hβ hroot hG
  have W := hW l ((Y : ℂ) • respHam p.1) (Y * E) 𝔟 d hH hHr hβ hm h𝔟 hroot hG hinv hsize
  have M := (hM l ((Y : ℂ) • respHam p.1) (Y * E) d hH hHr hβ hm hroot hG).1
  have hJ := loc_Jrow d hm hc
  have hε : 0 ≤ d.J 0 / d.m := by
    have h1 : 0 ≤ ∑ z, ‖d.C 0 z‖ ^ 4 / d.mass z :=
      Finset.sum_nonneg fun z _ => div_nonneg (by positivity) (hc z).le
    have h2 : 0 < d.m ^ 2 * d.mass 0 ^ 2 := by
      have := hc 0
      positivity
    have h0 : 0 ≤ d.J 0 := (mul_nonneg_iff_of_pos_left h2).1 (h1.trans (hJ 0))
    exact div_nonneg h0 hm.le
  refine ⟨hm, hc, hsym, hop, hCC, hrow, hinv.1, hinv.2, W.1, ?_, fun q => ?_, hJ, hε⟩
  · intro f
    have hcol : ∀ x, ∑ y, ‖(((fun _ : Site l => (1 : ℝ)) y / (fun _ : Site l => (1 : ℝ)) x : ℝ) :
        ℂ) * d.C y x‖ ^ 2 ≤ 1 ^ 2 * (d.m * d.mass x) := fun x => by
      simp only [div_one, Complex.ofReal_one, one_mul, one_pow]
      rw [← hrow x]
      exact le_of_eq (Finset.sum_congr rfl fun y _ => by rw [hsym])
    have h := W.2.2.2.2.2.2 (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl one_le_two hcol hcol f
    simp only [Complex.ofReal_one, one_mul, div_one, mul_one, loc_w2] at h
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at h2
    exact h2
  · have := M q
    rw [loc_w4 (fun k => (hc k).le), loc_w2,
      show Real.sqrt (∑ k, ‖q k‖ ^ 2) ^ 4 = (Real.sqrt (∑ k, ‖q k‖ ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at this
    exact this

/-! ### Noise and drift of `𝓛` -/

/-- The Ward identities at every state of a branch, in the units of §13: `C` symmetric and
`∑_z|C_xz|² = 𝔪c_x`. -/
private theorem loc_wardU {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    {p' : (Site l → ℝ) × ℝ} (hp' : p' ∈ U) :
    (∀ x z, (branchCl E γ Y ν p').C z x = (branchCl E γ Y ν p').C x z) ∧
      (∀ x, ∑ z, ‖(branchCl E γ Y ν p').C x z‖ ^ 2 =
        (branchCl E γ Y ν p').m * (branchCl E γ Y ν p').mass x) ∧
      (∀ x, 0 < (branchCl E γ Y ν p').y x) := by
  obtain ⟨hH, hHr, hroot, hG⟩ := loc_root hY hν hp'
  have hm : 0 < (branchCl E γ Y ν p').m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < (branchCl E γ Y ν p').β := by
    change 0 < Y ^ 2 * remVar γ p'.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨-, hsym, -, -, hrow⟩ := loc_ward hH hHr _ hm hβ hroot hG
  exact ⟨hsym, hrow, hroot.2.2⟩

/-- `T⁰_xz = |C_xz|²/𝔪 = γY·C_xz·C̄_xz` as a complex function of the state. -/
private theorem loc_T0fun (E γ Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (x z : Site l) :
    (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) = fun p' =>
      ((γ * Y : ℝ) : ℂ) * ((branchCl E γ Y ν p').C x z * star ((branchCl E γ Y ν p').C x z)) := by
  funext p'
  change ((‖(branchCl E γ Y ν p').C x z‖ ^ 2 / (1 / (γ * Y)) : ℝ) : ℂ) = _
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  field_simp

/-- The noise and drift of `T⁰_xz` from those of `C_xz`. -/
private theorem loc_T0 {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) p j =
      ((γ * Y : ℝ) : ℂ) * (noiseCoef γ (fun p' => (branchCl E γ Y ν p').C x z) p j *
        star ((branchCl E γ Y ν p).C x z) + (branchCl E γ Y ν p).C x z *
        star (noiseCoef γ (fun p' => (branchCl E γ Y ν p').C x z) p j))) ∧
    gen γ (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) p =
      ((γ * Y : ℝ) : ℂ) * (gen γ (fun p' => (branchCl E γ Y ν p').C x z) p *
        star ((branchCl E γ Y ν p).C x z) + (branchCl E γ Y ν p).C x z *
        star (gen γ (fun p' => (branchCl E γ Y ν p').C x z) p) +
        ∑ j, noiseCoef γ (fun p' => (branchCl E γ Y ν p').C x z) p j *
          star (noiseCoef γ (fun p' => (branchCl E γ Y ν p').C x z) p j)) := by
  have hC := (loc_smooth hγ hY hν hp).1 x z
  have P := loc_prod_clm hγ (Complex.conjCLE : ℂ →L[ℝ] ℂ) hC
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at P
  have hW : ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').C x z *
      starRingEnd ℂ ((branchCl E γ Y ν p').C x z)) p :=
    hC.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp p hC)
  rw [loc_T0fun]
  simp only [Complex.star_def]
  refine ⟨contDiffAt_const.mul hW, fun j => ?_, ?_⟩
  · rw [loc_nz_rsmul γ _ hW, P.1 j]
  · rw [loc_gen_rsmul γ _ hW, P.2]

/-- The noise and drift of the entries of `𝓛` from those of `T⁰`; both are symmetric. -/
private theorem loc_lapM {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    (∀ j x b, noiseM γ (branchLap E γ Y ν) p j x b =
      (if x = b then ∑ z, noiseCoef γ (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) p j
        else 0) - noiseCoef γ (fun p' => (((branchCl E γ Y ν p').T0 x b : ℝ) : ℂ)) p j) ∧
    (∀ x b, genM γ (branchLap E γ Y ν) p x b =
      (if x = b then ∑ z, gen γ (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) p
        else 0) - gen γ (fun p' => (((branchCl E γ Y ν p').T0 x b : ℝ) : ℂ)) p) ∧
    (∀ j x z, noiseCoef γ (fun p' => (((branchCl E γ Y ν p').T0 z x : ℝ) : ℂ)) p j =
      noiseCoef γ (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) p j) ∧
    (∀ x z, gen γ (fun p' => (((branchCl E γ Y ν p').T0 z x : ℝ) : ℂ)) p =
      gen γ (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) p) := by
  have hU : ∀ᶠ p' in 𝓝 p, p' ∈ U := hν.1.mem_nhds hp
  have hT := fun x z => (loc_T0 hγ hY hν hp x z).1
  have hlap : ∀ x b, (fun p' => branchLap E γ Y ν p' x b) =ᶠ[𝓝 p] fun p' =>
      (if x = b then ∑ z, (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ) else 0) -
        (((branchCl E γ Y ν p').T0 x b : ℝ) : ℂ) := fun x b =>
    hU.mono fun p' hp' => by
      have hrow := (loc_wardU hγ hY hν hp').2.1 x
      have hm : (branchCl E γ Y ν p').m ≠ 0 := by
        change 1 / (γ * Y) ≠ 0
        positivity
      simp only [branchLap, Matrix.map_apply, RespData.Lap, Matrix.sub_apply, diagonal_apply,
        of_apply]
      by_cases h : x = b
      · subst h
        simp only [ite_true]
        push_cast
        congr 1
        rw [← Complex.ofReal_sum]
        congr 1
        simp only [RespData.T0, ← Finset.sum_div, hrow]
        field_simp
      · simp [h]
  have hsym : ∀ x z, (fun p' => (((branchCl E γ Y ν p').T0 z x : ℝ) : ℂ)) =ᶠ[𝓝 p]
      fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ) := fun x z =>
    hU.mono fun p' hp' => by
      simp only [RespData.T0, (loc_wardU hγ hY hν hp').1 x z]
  refine ⟨fun j x b => ?_, fun x b => ?_, fun j x z => loc_nz_congr γ (hsym x z) j,
    fun x z => loc_gen_congr γ (hsym x z)⟩
  · simp only [noiseM, of_apply]
    rw [loc_nz_congr γ (hlap x b) j]
    by_cases h : x = b
    · simp only [h, ite_true]
      rw [loc_nz_sub γ (ContDiffAt.sum fun z _ => hT b z) (hT b b),
        loc_nz_sum γ _ (fun z => hT b z)]
    · simp only [h, ite_false]
      rw [loc_nz_sub γ contDiffAt_const (hT x b), loc_nz_const]
  · simp only [genM, of_apply]
    rw [loc_gen_congr γ (hlap x b)]
    by_cases h : x = b
    · simp only [h, ite_true]
      rw [loc_gen_sub γ (ContDiffAt.sum fun z _ => hT b z) (hT b b),
        loc_gen_sum γ _ (fun z => hT b z)]
    · simp only [h, ite_false]
      rw [loc_gen_sub γ contDiffAt_const (hT x b), loc_gen_const]

/-! ### Row estimates -/

omit [NeZero l] in
/-- `ε·ε^{1/3} = (ε^{2/3})²`. -/
private theorem loc_eps {ε : ℝ} (hε : 0 ≤ ε) : ε * ε ^ (1 / 3 : ℝ) = (ε ^ (2 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε]
  calc ε * ε ^ (1 / 3 : ℝ) = ε ^ (1 : ℝ) * ε ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
    _ = ε ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add' hε (by norm_num)).symm
    _ = _ := by norm_num

omit [NeZero l] in
/-- `(∑ ab/c)² ≤ (∑ a²/c)(∑ b²/c)`. -/
private theorem loc_cs_c {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    (∑ i ∈ s, a i * b i / c i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 / c i) * ∑ i ∈ s, b i ^ 2 / c i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i / Real.sqrt (c i))
    (fun i => b i / Real.sqrt (c i))
  have e1 : ∀ i, a i / Real.sqrt (c i) * (b i / Real.sqrt (c i)) = a i * b i / c i := fun i => by
    rw [div_mul_div_comm, Real.mul_self_sqrt (hc i).le]
  have e2 : ∀ i, (a i / Real.sqrt (c i)) ^ 2 = a i ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  have e3 : ∀ i, (b i / Real.sqrt (c i)) ^ 2 = b i ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  simp only [e1, e2, e3] at h
  exact h

omit [NeZero l] in
/-- `(∑ p a b)² ≤ (∑ p a²)(∑ p b²)` for `p ≥ 0`. -/
private theorem loc_cs_p {ι : Type*} (s : Finset ι) (p a b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, p i * a i * b i) ^ 2 ≤ (∑ i ∈ s, p i * a i ^ 2) * ∑ i ∈ s, p i * b i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i) * a i)
    (fun i => Real.sqrt (p i) * b i)
  have e1 : ∀ i, Real.sqrt (p i) * a i * (Real.sqrt (p i) * b i) = p i * a i * b i := fun i => by
    have := Real.mul_self_sqrt (hp i)
    linear_combination a i * b i * this
  have e2 : ∀ i, (Real.sqrt (p i) * a i) ^ 2 = p i * a i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hp i)]
  have e3 : ∀ i, (Real.sqrt (p i) * b i) ^ 2 = p i * b i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hp i)]
  simp only [e1, e2, e3] at h
  exact h

/-- Entry of a product through a diagonal. -/
private theorem loc_mdm (M N : Matrix (Site l) (Site l) ℂ) (w : Site l → ℂ) (a b : Site l) :
    (M * diagonal w * N) a b = ∑ k, M a k * w k * N k b := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_diagonal]

/-- The internal row bound behind (13.10): for every row `x` and weights `q`,
`∑ⱼ|∑_z N(j)_xz q_z|² ≤ 2C₀²𝔪c_xε^{2/3}∑|q|²`, from the white covariance of `ξ`, Hölder and the
first clause of (13.8). -/
private theorem loc_int (d : RespData l) {C₀ : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hS : L2cLe d.mass d.S C₀)
    (hM : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2)
    (hJ : ∀ x, ∑ z, ‖d.C x z‖ ^ 4 / d.mass z ≤ d.m ^ 2 * d.mass x ^ 2 * d.J 0)
    (hε : 0 ≤ d.J 0 / d.m) (x : Site l) (q : Site l → ℂ) :
    ∑ j, ‖∑ z, d.Nxi j x z * q z‖ ^ 2 ≤
      2 * C₀ ^ 2 * d.m * d.mass x * (d.J 0 / d.m) ^ (2 / 3 : ℝ) * ∑ z, ‖q z‖ ^ 2 := by
  set ε := d.J 0 / d.m with hεd
  set ρ : Site l → ℂ := fun k => -(d.C x k * (d.C *ᵥ q) k) with hρ
  have hI : ∀ j, ∑ z, d.Nxi j x z * q z = ∑ k, ρ k * d.ξ j k := fun j => by
    simp only [RespData.Nxi, Matrix.neg_apply, loc_mdm, hρ, mulVec, dotProduct]
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by
      ring)
  have hW := loc_white d hm hc hS ρ
  simp only [← hI] at hW
  set Q := ∑ z, ‖q z‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun z _ => sq_nonneg _
  have hR : ∑ k, ‖ρ k‖ ^ 2 / d.mass k ≤ 2 * d.m ^ 2 * d.mass x * ε ^ (2 / 3 : ℝ) * Q := by
    have e : ∑ k, ‖ρ k‖ ^ 2 / d.mass k =
        ∑ k, ‖d.C x k‖ ^ 2 * ‖(d.C *ᵥ q) k‖ ^ 2 / d.mass k :=
      Finset.sum_congr rfl fun k _ => by rw [hρ, norm_neg, norm_mul, mul_pow]
    rw [e]
    have h1 := loc_cs_c Finset.univ (fun k => ‖d.C x k‖ ^ 2) (fun k => ‖(d.C *ᵥ q) k‖ ^ 2)
      d.mass hc
    simp only [← pow_mul] at h1
    have h2 : (∑ k, ‖d.C x k‖ ^ 2 * ‖(d.C *ᵥ q) k‖ ^ 2 / d.mass k) ^ 2 ≤
        (2 * d.m ^ 2 * d.mass x * ε ^ (2 / 3 : ℝ) * Q) ^ 2 := by
      refine h1.trans ?_
      have hJx := hJ x
      have hMq := hM q
      have hJe : d.J 0 = ε * d.m := by rw [hεd]; field_simp
      have e3 := loc_eps hε
      have hA : 0 ≤ ∑ k, ‖d.C x k‖ ^ 4 / d.mass k :=
        Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hc k).le
      have hB : 0 ≤ ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k :=
        Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hc k).le
      have hr : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε _
      calc (∑ k, ‖d.C x k‖ ^ 4 / d.mass k) * ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
            (d.m ^ 2 * d.mass x ^ 2 * d.J 0) * (2 * d.m * ε ^ (1 / 3 : ℝ) * Q ^ 2) :=
            mul_le_mul hJx hMq hB (le_trans hA hJx)
        _ = 2 * d.m ^ 4 * d.mass x ^ 2 * (ε * ε ^ (1 / 3 : ℝ)) * Q ^ 2 := by rw [hJe]; ring
        _ = 2 * d.m ^ 4 * d.mass x ^ 2 * (ε ^ (2 / 3 : ℝ)) ^ 2 * Q ^ 2 := by rw [e3]
        _ ≤ (2 * d.m ^ 2 * d.mass x * ε ^ (2 / 3 : ℝ) * Q) ^ 2 := by
          have : 0 ≤ d.m ^ 4 * d.mass x ^ 2 * (ε ^ (2 / 3 : ℝ)) ^ 2 * Q ^ 2 := by positivity
          nlinarith
    have hpos : 0 ≤ 2 * d.m ^ 2 * d.mass x * ε ^ (2 / 3 : ℝ) * Q := by
      have := hc x
      have := Real.rpow_nonneg hε (2 / 3 : ℝ)
      positivity
    exact le_of_pow_le_pow_left₀ two_ne_zero hpos h2
  calc _ ≤ C₀ ^ 2 / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k := hW
    _ ≤ C₀ ^ 2 / d.m * (2 * d.m ^ 2 * d.mass x * ε ^ (2 / 3 : ℝ) * Q) :=
        mul_le_mul_of_nonneg_left hR (div_nonneg (sq_nonneg _) hm.le)
    _ = _ := by field_simp

/-- `P_xz = |C_xz|²/(𝔪c_x)`. -/
private theorem loc_P (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) (x z : Site l) :
    d.P x z = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := by
  have := (hc x).ne'
  have := (hc z).ne'
  have := hm.ne'
  simp only [RespData.P, RespData.D]
  field_simp

/-- `V_x(f)` for a real test. -/
private theorem loc_var (d : RespData l) (f : Site l → ℝ) (x : Site l) :
    d.varAt (fun i => (f i : ℂ)) x = ∑ z, d.P x z * (f z - f x) ^ 2 := by
  simp only [RespData.varAt]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The first row bound of (13.10) before division by `c_x²`. -/
private theorem loc_row1 (d : RespData l) {C₀ CW : ℝ} (hCW : 0 ≤ CW) (hm : 0 < d.m)
    (hc : ∀ x, 0 < d.mass x)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hS : L2cLe d.mass d.S C₀)
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ CW * (d.J 0 / d.m))
    (hM : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2)
    (hJ : ∀ x, ∑ z, ‖d.C x z‖ ^ 4 / d.mass z ≤ d.m ^ 2 * d.mass x ^ 2 * d.J 0)
    (hε : 0 ≤ d.J 0 / d.m) (f : Site l → ℝ) (x : Site l) :
    ∑ j, ‖∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) *
        d.C x z) * star (d.C x z) + d.C x z * star (d.Nxi j x z +
        ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z)) * ((f x : ℂ) - f z)‖ ^ 2 ≤
      (16 * C₀ ^ 2 + 8 * CW) * d.mass x ^ 2 * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) *
        ∑ z, d.P x z * (f z - f x) ^ 2 := by
  set ε := d.J 0 / d.m with hεd
  set V := ∑ z, d.P x z * (f z - f x) ^ 2 with hV
  have hP0 : ∀ z, 0 ≤ d.P x z := fun z => by
    rw [loc_P d hm hc]
    exact div_nonneg (sq_nonneg _) (mul_pos hm (hc x)).le
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun z _ => mul_nonneg (hP0 z) (sq_nonneg _)
  have hP1 : ∑ z, d.P x z = 1 := by
    simp only [loc_P d hm hc, ← Finset.sum_div, hrow x]
    exact div_self (mul_pos hm (hc x)).ne'
  set I : Site l → ℂ := fun j => ∑ z, d.Nxi j x z * (star (d.C x z) * ((f x - f z : ℝ) : ℂ))
    with hI
  set Ex : Site l → ℝ := fun j => d.mass x * ∑ z, d.P x z *
    ((d.u j x).im + (d.u j z).im) * (f x - f z) with hEx
  have hsplit : ∀ j, ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z +
      ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z) * star (d.C x z) + d.C x z *
      star (d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z)) *
      ((f x : ℂ) - f z) = ((d.m⁻¹ : ℝ) : ℂ) * (I j + star (I j)) + (Ex j : ℂ) := fun j => by
    simp only [hI, hEx, star_sum]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [loc_P d hm hc]
    have hm' : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    have hc' : (d.mass x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc x).ne'
    simp only [star_add, star_mul', star_sub, star_div₀, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj, map_ofNat]
    have hcc' : d.C x z * (starRingEnd ℂ) (d.C x z) = ((‖d.C x z‖ : ℂ)) ^ 2 := by
      rw [Complex.mul_conj']
    push_cast
    field_simp
    linear_combination (((d.u j x).im + (d.u j z).im : ℂ) * (f x - f z) * 2) * hcc'
  simp only [hsplit]
  have hq : ∑ z, ‖star (d.C x z) * ((f x - f z : ℝ) : ℂ)‖ ^ 2 = d.m * d.mass x * V := by
    rw [hV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, loc_P d hm hc]
    have := (hc x).ne'
    have := hm.ne'
    field_simp
    ring
  have hI2 : ∑ j, ‖I j‖ ^ 2 ≤
      2 * C₀ ^ 2 * d.m * d.mass x * ε ^ (2 / 3 : ℝ) * (d.m * d.mass x * V) := by
    have h := loc_int d hm hc hS hM hJ hε x (fun z => star (d.C x z) * ((f x - f z : ℝ) : ℂ))
    rw [hq] at h
    exact h
  have hw : ∀ y, ∑ j, (d.u j y).im ^ 2 ≤ CW * ε := fun y =>
    (Finset.sum_le_sum fun j _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2).trans (hu y)
  have hE2 : ∑ j, Ex j ^ 2 ≤ d.mass x ^ 2 * (4 * CW * ε) * V := by
    have h1 : ∀ j, Ex j ^ 2 ≤ d.mass x ^ 2 *
        ((∑ z, d.P x z * ((d.u j x).im + (d.u j z).im) ^ 2) * V) := fun j => by
      rw [hEx]
      simp only
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h := loc_cs_p Finset.univ (d.P x) (fun z => (d.u j x).im + (d.u j z).im)
        (fun z => f x - f z) hP0
      have hb : ∑ z, d.P x z * (f x - f z) ^ 2 = V := by
        rw [hV]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hb] at h
      exact h
    have h2 : ∑ j, ∑ z, d.P x z * ((d.u j x).im + (d.u j z).im) ^ 2 ≤ 4 * CW * ε := by
      rw [Finset.sum_comm]
      calc _ ≤ ∑ z, d.P x z * (4 * CW * ε) := Finset.sum_le_sum fun z _ => by
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (hP0 z)
              calc ∑ j, ((d.u j x).im + (d.u j z).im) ^ 2 ≤
                    ∑ j, (2 * (d.u j x).im ^ 2 + 2 * (d.u j z).im ^ 2) :=
                    Finset.sum_le_sum fun j _ => by
                      nlinarith [sq_nonneg ((d.u j x).im - (d.u j z).im)]
                _ = 2 * (∑ j, (d.u j x).im ^ 2) + 2 * ∑ j, (d.u j z).im ^ 2 := by
                    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
                _ ≤ 4 * CW * ε := by linarith [hw x, hw z]
        _ = 4 * CW * ε := by rw [← Finset.sum_mul, hP1, one_mul]
    calc ∑ j, Ex j ^ 2 ≤ ∑ j, d.mass x ^ 2 *
          ((∑ z, d.P x z * ((d.u j x).im + (d.u j z).im) ^ 2) * V) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = d.mass x ^ 2 * (∑ j, ∑ z, d.P x z * ((d.u j x).im + (d.u j z).im) ^ 2) * V := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ d.mass x ^ 2 * (4 * CW * ε) * V := by
          have := sq_nonneg (d.mass x)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 this) hV0
  have hmi : 0 ≤ d.m⁻¹ := inv_nonneg.2 hm.le
  have hstep : ∀ j, ‖((d.m⁻¹ : ℝ) : ℂ) * (I j + star (I j)) + (Ex j : ℂ)‖ ^ 2 ≤
      8 * d.m⁻¹ ^ 2 * ‖I j‖ ^ 2 + 2 * Ex j ^ 2 := fun j => by
    have h1 := loc_sq_add (((d.m⁻¹ : ℝ) : ℂ) * (I j + star (I j))) (Ex j : ℂ)
    have h3 : ‖I j + star (I j)‖ ≤ 2 * ‖I j‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_star]
      linarith
    have h2 : ‖((d.m⁻¹ : ℝ) : ℂ) * (I j + star (I j))‖ ^ 2 ≤ 4 * d.m⁻¹ ^ 2 * ‖I j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmi, mul_pow]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [sq_nonneg d.m⁻¹]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    linarith
  have he : 0 ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε _
  calc ∑ j, ‖((d.m⁻¹ : ℝ) : ℂ) * (I j + star (I j)) + (Ex j : ℂ)‖ ^ 2 ≤
        ∑ j, (8 * d.m⁻¹ ^ 2 * ‖I j‖ ^ 2 + 2 * Ex j ^ 2) := Finset.sum_le_sum fun j _ => hstep j
    _ = 8 * d.m⁻¹ ^ 2 * (∑ j, ‖I j‖ ^ 2) + 2 * ∑ j, Ex j ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 8 * d.m⁻¹ ^ 2 * (2 * C₀ ^ 2 * d.m * d.mass x * ε ^ (2 / 3 : ℝ) *
          (d.m * d.mass x * V)) + 2 * (d.mass x ^ 2 * (4 * CW * ε) * V) := by
        have := sq_nonneg d.m⁻¹
        nlinarith
    _ = 16 * C₀ ^ 2 * d.mass x ^ 2 * ε ^ (2 / 3 : ℝ) * V + 8 * CW * d.mass x ^ 2 * ε * V := by
        field_simp
        ring
    _ ≤ (16 * C₀ ^ 2 + 8 * CW) * d.mass x ^ 2 * (ε ^ (2 / 3 : ℝ) + ε) * V := by
        have h1 : 0 ≤ C₀ ^ 2 * d.mass x ^ 2 * ε * V := by positivity
        have h2 : 0 ≤ CW * d.mass x ^ 2 * ε ^ (2 / 3 : ℝ) * V := by positivity
        nlinarith

/-- A matrix of Laplacian shape `M_xb = δ_xb∑_z τ_xz − τ_xb` acts by
`(Mf)_x = ∑_z τ_xz(f_x − f_z)`. -/
private theorem loc_lapvec {R : Type*} [CommRing R] (M : Matrix (Site l) (Site l) R)
    (τ : Site l → Site l → R)
    (hM : ∀ x b, M x b = (if x = b then ∑ z, τ x z else 0) - τ x b) (f : Site l → R)
    (x : Site l) : (M *ᵥ f) x = ∑ z, τ x z * (f x - f z) := by
  simp only [mulVec, dotProduct, hM, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub, Finset.sum_mul]

/-- The quadratic form of a symmetric matrix of Laplacian shape:
`f·Mh = ½∑_{x,z} τ_xz(f_x − f_z)(h_x − h_z)`. -/
private theorem loc_lapform {R : Type*} [Field R] [CharZero R] (M : Matrix (Site l) (Site l) R)
    (τ : Site l → Site l → R)
    (hM : ∀ x b, M x b = (if x = b then ∑ z, τ x z else 0) - τ x b)
    (hτ : ∀ x z, τ z x = τ x z) (f h : Site l → R) :
    f ⬝ᵥ (M *ᵥ h) = (1 / 2 : R) * ∑ x, ∑ z, τ x z * (f x - f z) * (h x - h z) := by
  have h1 : f ⬝ᵥ (M *ᵥ h) = ∑ x, ∑ z, f x * τ x z * (h x - h z) := by
    simp only [dotProduct, loc_lapvec M τ hM h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have h2 : f ⬝ᵥ (M *ᵥ h) = -∑ x, ∑ z, f z * τ x z * (h x - h z) := by
    rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun z _ => by rw [hτ]; ring
  have h3 : ∑ x, ∑ z, τ x z * (f x - f z) * (h x - h z) =
      (∑ x, (∑ z, f x * τ x z * (h x - h z))) - ∑ x, ∑ z, f z * τ x z * (h x - h z) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h3]
  linear_combination (1 / 2 : R) * h1 + (1 / 2 : R) * h2

/-- `𝔪⁻¹ = γY` for the §13 data. -/
private theorem loc_minv (E γ Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (p : (Site l → ℝ) × ℝ) : (branchCl E γ Y ν p).m⁻¹ = γ * Y := by
  change (1 / (γ * Y))⁻¹ = γ * Y
  rw [one_div, inv_inv]

/-- `u(j) = Z(j) − ξ(j)` when `I − 𝒬` is invertible. -/
private theorem loc_u_eq (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j x : Site l) :
    d.u j x = d.Zdir j x - d.ξ j x := by
  have h : d.S * d.Qd = d.S - 1 := by
    have e : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
    rw [mul_sub, mul_one] at e
    rw [← e]
    abel
  simp only [RespData.u, RespData.ξ, h, sub_mulVec, one_mulVec, neg_sub, Pi.sub_apply]

/-- `Z(j)_x = δ_xj/√(𝔪c_j)`. -/
private theorem loc_Zdir_sum (d : RespData l) (α : Site l → ℂ) (j : Site l) :
    ∑ x, α x * d.Zdir j x = α j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
  simp only [RespData.Zdir, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The exterior noise `Im u` is white up to the inverse cap:
`∑ⱼ(∑ₓ αₓ Im u(j)ₓ)² ≤ 2(1 + C₀²)𝔪⁻¹∑ₓ αₓ²/cₓ` for real `α`. -/
private theorem loc_white_u (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a) {C₀ : ℝ}
    (hdet : IsUnit (1 - d.Qd).det) (hS : L2cLe d.mass d.S C₀) (α : Site l → ℝ) :
    ∑ j, (∑ x, α x * (d.u j x).im) ^ 2 ≤ 2 * (1 + C₀ ^ 2) / d.m * ∑ x, α x ^ 2 / d.mass x := by
  have hW := loc_white d hm hc hS (fun x => (α x : ℂ))
  have h1 : ∀ j, (∑ x, α x * (d.u j x).im) ^ 2 ≤
      2 * (α j ^ 2 / (d.m * d.mass j)) + 2 * ‖∑ x, (α x : ℂ) * d.ξ j x‖ ^ 2 := fun j => by
    have e : ∑ x, α x * (d.u j x).im = (∑ x, (α x : ℂ) * d.u j x).im := by
      rw [Complex.im_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Complex.im_ofReal_mul]
    have e2 : ∑ x, (α x : ℂ) * d.u j x = (α j : ℂ) * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) -
        ∑ x, (α x : ℂ) * d.ξ j x := by
      simp only [loc_u_eq d hdet, mul_sub, Finset.sum_sub_distrib, loc_Zdir_sum]
    have h3 : (∑ x, α x * (d.u j x).im) ^ 2 ≤ ‖∑ x, (α x : ℂ) * d.u j x‖ ^ 2 := by
      rw [e, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    refine h3.trans ?_
    rw [e2, sub_eq_add_neg]
    refine (loc_sq_add _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, Real.norm_eq_abs,
      sq_abs, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt (mul_pos hm (hc j)).le]
    rw [mul_one_div]
  calc ∑ j, (∑ x, α x * (d.u j x).im) ^ 2 ≤
        ∑ j, (2 * (α j ^ 2 / (d.m * d.mass j)) + 2 * ‖∑ x, (α x : ℂ) * d.ξ j x‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = 2 / d.m * (∑ x, α x ^ 2 / d.mass x) + 2 * ∑ j, ‖∑ x, (α x : ℂ) * d.ξ j x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        have := (hc x).ne'
        have := hm.ne'
        field_simp
    _ ≤ 2 / d.m * (∑ x, α x ^ 2 / d.mass x) + 2 * (C₀ ^ 2 / d.m * ∑ x, α x ^ 2 / d.mass x) := by
        have e : ∑ k, ‖(α k : ℂ)‖ ^ 2 / d.mass k = ∑ x, α x ^ 2 / d.mass x :=
          Finset.sum_congr rfl fun k _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [e] at hW
        linarith
    _ = 2 * (1 + C₀ ^ 2) / d.m * ∑ x, α x ^ 2 / d.mass x := by ring

/-- The internal coefficient of the second clause of (13.10) for tests centred at `b`:
`|∑_{x,z} C_xb C_bz C̄_xz (φ_x − φ_z)(ψ_x − ψ_z)|² ≤ 16(∑|C_bx|²φ²)(∑|C_bx|²ψ²)`. -/
private theorem loc_kappa (d : RespData l) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (hCC : ∀ x z, ‖(d.C * d.Cᴴ) x z‖ ≤ ‖d.C x z‖) (b : Site l)
    (φ ψ : Site l → ℝ) :
    ‖∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * (((φ x - φ z) * (ψ x - ψ z) : ℝ) : ℂ)‖ ^ 2 ≤
      16 * ((∑ x, ‖d.C b x‖ ^ 2 * φ x ^ 2) * ∑ x, ‖d.C b x‖ ^ 2 * ψ x ^ 2) := by
  set A := ∑ x, ‖d.C b x‖ ^ 2 * φ x ^ 2 with hA
  set B := ∑ x, ‖d.C b x‖ ^ 2 * ψ x ^ 2 with hB
  set S1 := ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ x * ψ x : ℝ) : ℂ) with hS1
  set S2 := ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ x * ψ z : ℝ) : ℂ) with hS2
  have hswap : ∀ g : Site l → Site l → ℂ, ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * g z x =
      ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * g x z := fun g => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hsym b z, hsym x b, hsym x z]
    ring
  have hκ : ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) *
      (((φ x - φ z) * (ψ x - ψ z) : ℝ) : ℂ) = 2 * S1 - 2 * S2 := by
    have e1 : ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ z * ψ z : ℝ) : ℂ) = S1 :=
      hswap fun x z => ((φ x * ψ x : ℝ) : ℂ)
    have e2 : ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ z * ψ x : ℝ) : ℂ) = S2 :=
      hswap fun x z => ((φ x * ψ z : ℝ) : ℂ)
    have e : ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) *
        (((φ x - φ z) * (ψ x - ψ z) : ℝ) : ℂ) =
        S1 - S2 - (∑ x, (∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ z * ψ x : ℝ) : ℂ))) +
          ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) * ((φ z * ψ z : ℝ) : ℂ) := by
      rw [hS1, hS2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      push_cast
      ring
    rw [e, e2, e1]
    ring
  have hT1 : ‖S1‖ ^ 2 ≤ A * B := by
    have e : S1 = ∑ x, d.C x b * ((φ x * ψ x : ℝ) : ℂ) * (d.C * d.Cᴴ) b x := by
      rw [hS1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [conjTranspose_apply]
      ring
    have h1 : ‖S1‖ ≤ ∑ x, ‖d.C b x‖ ^ 2 * |φ x| * |ψ x| := by
      rw [e]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsym b x]
      have := hCC b x
      have h0 : 0 ≤ |φ x| * |ψ x| := by positivity
      calc ‖d.C b x‖ * (|φ x| * |ψ x|) * ‖(d.C * d.Cᴴ) b x‖ ≤
            ‖d.C b x‖ * (|φ x| * |ψ x|) * ‖d.C b x‖ :=
            mul_le_mul_of_nonneg_left this (mul_nonneg (norm_nonneg _) h0)
        _ = _ := by ring
    have h2 := loc_cs_p Finset.univ (fun x => ‖d.C b x‖ ^ 2) (fun x => |φ x|) (fun x => |ψ x|)
      (fun x => sq_nonneg _)
    simp only [sq_abs] at h2
    calc ‖S1‖ ^ 2 ≤ (∑ x, ‖d.C b x‖ ^ 2 * |φ x| * |ψ x|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ A * B := h2
  have hT2 : ‖S2‖ ^ 2 ≤ A * B := by
    set q : Site l → ℂ := fun z => d.C b z * (ψ z : ℂ) with hq
    have e : S2 = ∑ x, (d.C x b * (φ x : ℂ)) * star ((d.C *ᵥ star q) x) := by
      rw [hS2]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mulVec, dotProduct, star_sum, star_mul', star_star, Finset.mul_sum, hq,
        Pi.star_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      push_cast
      ring
    have h1 := loc_ccs Finset.univ (fun x => d.C x b * (φ x : ℂ))
      (fun x => star ((d.C *ᵥ star q) x))
    rw [← e] at h1
    have h2 : ∑ x, ‖star ((d.C *ᵥ star q) x)‖ ^ 2 ≤ B := by
      simp only [norm_star]
      have := hop (star q)
      rw [one_pow, one_mul] at this
      refine this.trans (le_of_eq ?_)
      rw [hB]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Pi.star_apply, norm_star, hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs]
    have h3 : ∑ x, ‖d.C x b * (φ x : ℂ)‖ ^ 2 = A := by
      rw [hA]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hsym b x]
    rw [h3] at h1
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hA0)
  rw [hκ, sub_eq_add_neg]
  refine (loc_sq_add _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_two, mul_pow, mul_pow]
  nlinarith

/-- `∑_x |C_bx|²(f_x − f_b)² = 𝔪c_b V_b(f)`. -/
private theorem loc_var' (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (f : Site l → ℝ) (b : Site l) :
    ∑ x, ‖d.C b x‖ ^ 2 * (f x - f b) ^ 2 = d.m * d.mass b * ∑ z, d.P b z * (f z - f b) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [loc_P d hm hc]
  have := (hc b).ne'
  have := hm.ne'
  field_simp

/-- The second clause of (13.10) before the identification of `f·𝓛h`. -/
private theorem loc_row2 (d : RespData l) {C₀ : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hCC : ∀ x z, ‖(d.C * d.Cᴴ) x z‖ ≤ ‖d.C x z‖) (hdet : IsUnit (1 - d.Qd).det)
    (hS : L2cLe d.mass d.S C₀) (f h : Site l → ℝ) :
    ∑ j, ‖(1 / 2 : ℂ) * ∑ x, ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z +
        ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z) * star (d.C x z) +
        d.C x z * star (d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) *
        d.C x z)) * (((f x : ℂ) - f z) * ((h x : ℂ) - h z))‖ ^ 2 ≤
      (36 * C₀ ^ 2 + 4) / d.m * ∑ x, d.mass x * (∑ z, d.P x z * (f z - f x) ^ 2) *
        ∑ z, d.P x z * (h z - h x) ^ 2 := by
  set δ : Site l → Site l → ℝ := fun x z => (f x - f z) * (h x - h z) with hδ
  set Vf : Site l → ℝ := fun x => ∑ z, d.P x z * (f z - f x) ^ 2 with hVf
  set Vh : Site l → ℝ := fun x => ∑ z, d.P x z * (h z - h x) ^ 2 with hVh
  have hP0 : ∀ x z, 0 ≤ d.P x z := fun x z => by
    rw [loc_P d hm hc]
    exact div_nonneg (sq_nonneg _) (mul_pos hm (hc x)).le
  have hVf0 : ∀ x, 0 ≤ Vf x := fun x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hP0 x z) (sq_nonneg _)
  have hVh0 : ∀ x, 0 ≤ Vh x := fun x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hP0 x z) (sq_nonneg _)
  set SV := ∑ x, d.mass x * Vf x * Vh x with hSV
  have hSV0 : 0 ≤ SV := Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (hc x).le (hVf0 x)) (hVh0 x)
  set κ : Site l → ℂ := fun k => ∑ x, ∑ z, d.C x k * d.C k z * star (d.C x z) * (δ x z : ℂ)
    with hκ
  set S : Site l → ℂ := fun j => ∑ x, ∑ z, d.Nxi j x z * star (d.C x z) * (δ x z : ℂ) with hS'
  set α : Site l → ℝ := fun x => d.m⁻¹ * ∑ z, ‖d.C x z‖ ^ 2 * δ x z with hα
  set X : Site l → ℝ := fun j => ∑ x, α x * (d.u j x).im with hX
  have hsplit : ∀ j, (1 / 2 : ℂ) * ∑ x, ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z +
      ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z) * star (d.C x z) +
      d.C x z * star (d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) *
      d.C x z)) * (((f x : ℂ) - f z) * ((h x : ℂ) - h z)) =
      ((d.m⁻¹ / 2 : ℝ) : ℂ) * (S j + star (S j)) + (X j : ℂ) := fun j => by
    have hcc : ∀ x z, d.C x z * star (d.C x z) = ((‖d.C x z‖ ^ 2 : ℝ) : ℂ) := fun x z => by
      rw [Complex.star_def, Complex.mul_conj']
      push_cast
      ring
    have e1 : ∑ x, ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z +
        ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z) * star (d.C x z) +
        d.C x z * star (d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) *
        d.C x z)) * (((f x : ℂ) - f z) * ((h x : ℂ) - h z)) =
        ((d.m⁻¹ : ℝ) : ℂ) * (S j + star (S j)) +
        (∑ x, (∑ z, ((d.m⁻¹ * ((d.u j x).im * ‖d.C x z‖ ^ 2 * δ x z) : ℝ) : ℂ))) +
        ∑ x, ∑ z, ((d.m⁻¹ * ((d.u j z).im * ‖d.C x z‖ ^ 2 * δ x z) : ℝ) : ℂ) := by
      simp only [hS', star_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      have := hcc x z
      rw [Complex.star_def] at this
      simp only [hδ]
      push_cast at this ⊢
      linear_combination (((d.u j x).im + (d.u j z).im : ℂ) * ((f x : ℂ) - f z) *
        ((h x : ℂ) - h z) * ((d.m : ℂ)⁻¹)) * this
    have e2 : ∑ x, ∑ z, ((d.m⁻¹ * ((d.u j z).im * ‖d.C x z‖ ^ 2 * δ x z) : ℝ) : ℂ) =
        ∑ x, ∑ z, ((d.m⁻¹ * ((d.u j x).im * ‖d.C x z‖ ^ 2 * δ x z) : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hsym z x]
      simp only [hδ]
      push_cast
      ring
    have e3 : ∑ x, ∑ z, ((d.m⁻¹ * ((d.u j x).im * ‖d.C x z‖ ^ 2 * δ x z) : ℝ) : ℂ) =
        (X j : ℂ) := by
      simp only [hX, hα]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [e1, e2, e3]
    push_cast
    ring
  -- the internal part
  have hSk : ∀ j, S j = ∑ k, (-κ k) * d.ξ j k := fun j => by
    calc S j = ∑ x, ∑ z, ∑ k, -(d.C x k * d.ξ j k * d.C k z * star (d.C x z) * (δ x z : ℂ)) := by
          simp only [hS', RespData.Nxi, Matrix.neg_apply, loc_mdm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
          rw [neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      _ = ∑ x, ∑ k, ∑ z, -(d.C x k * d.ξ j k * d.C k z * star (d.C x z) * (δ x z : ℂ)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ k, ∑ x, ∑ z, -(d.C x k * d.ξ j k * d.C k z * star (d.C x z) * (δ x z : ℂ)) :=
          Finset.sum_comm
      _ = _ := by
          simp only [hκ, Finset.sum_mul, neg_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
  have hκb : ∀ b, ‖κ b‖ ^ 2 ≤ 16 * (d.m * d.mass b * Vf b) * (d.m * d.mass b * Vh b) := by
    intro b
    have hk := loc_kappa d hsym hop hCC b (fun x => f x - f b) (fun x => h x - h b)
    simp only [sub_sub_sub_cancel_right, loc_var' d hm hc] at hk
    have e : κ b = ∑ x, ∑ z, d.C x b * d.C b z * star (d.C x z) *
        (((f x - f z) * (h x - h z) : ℝ) : ℂ) := rfl
    rw [e]
    refine hk.trans (le_of_eq ?_)
    ring
  have hSS : ∑ j, ‖S j‖ ^ 2 ≤ 16 * C₀ ^ 2 * d.m * SV := by
    have hW := loc_white d hm hc hS (fun k => -κ k)
    simp only [← hSk] at hW
    refine hW.trans ?_
    have h2 : ∑ k, ‖-κ k‖ ^ 2 / d.mass k ≤ ∑ k, 16 * d.m ^ 2 * (d.mass k * Vf k * Vh k) :=
      Finset.sum_le_sum fun k _ => by
        rw [norm_neg, div_le_iff₀ (hc k)]
        refine (hκb k).trans (le_of_eq ?_)
        ring
    rw [← Finset.mul_sum] at h2
    calc C₀ ^ 2 / d.m * ∑ k, ‖-κ k‖ ^ 2 / d.mass k ≤ C₀ ^ 2 / d.m * (16 * d.m ^ 2 * SV) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg (sq_nonneg _) hm.le)
      _ = 16 * C₀ ^ 2 * d.m * SV := by field_simp
  -- the exterior part
  have hXX : ∑ j, X j ^ 2 ≤ 2 * (1 + C₀ ^ 2) / d.m * SV := by
    refine (loc_white_u d hm hc hdet hS α).trans (mul_le_mul_of_nonneg_left ?_ (by
      have := hm.le
      positivity))
    refine Finset.sum_le_sum fun x _ => ?_
    have eα : α x = d.mass x * ∑ z, d.P x z * (f x - f z) * (h x - h z) := by
      simp only [hα, hδ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [loc_P d hm hc]
      have := (hc x).ne'
      have := hm.ne'
      field_simp
    have hcs := loc_cs_p Finset.univ (d.P x) (fun z => f x - f z) (fun z => h x - h z) (hP0 x)
    have ef : ∑ z, d.P x z * (f x - f z) ^ 2 = Vf x :=
      Finset.sum_congr rfl fun z _ => by ring
    have eh : ∑ z, d.P x z * (h x - h z) ^ 2 = Vh x :=
      Finset.sum_congr rfl fun z _ => by ring
    rw [ef, eh] at hcs
    rw [eα, div_le_iff₀ (hc x), mul_pow]
    have := hc x
    calc d.mass x ^ 2 * (∑ z, d.P x z * (f x - f z) * (h x - h z)) ^ 2 ≤
          d.mass x ^ 2 * (Vf x * Vh x) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by ring
  have hstep : ∀ j, ‖((d.m⁻¹ / 2 : ℝ) : ℂ) * (S j + star (S j)) + (X j : ℂ)‖ ^ 2 ≤
      2 * d.m⁻¹ ^ 2 * ‖S j‖ ^ 2 + 2 * X j ^ 2 := fun j => by
    have h1 := loc_sq_add (((d.m⁻¹ / 2 : ℝ) : ℂ) * (S j + star (S j))) (X j : ℂ)
    have h3 : ‖S j + star (S j)‖ ≤ 2 * ‖S j‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_star]
      linarith
    have hmi : 0 ≤ d.m⁻¹ / 2 := by
      have := inv_nonneg.2 hm.le
      positivity
    have h2 : ‖((d.m⁻¹ / 2 : ℝ) : ℂ) * (S j + star (S j))‖ ^ 2 ≤ d.m⁻¹ ^ 2 * ‖S j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmi, mul_pow]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have : (d.m⁻¹ / 2) ^ 2 * (2 * ‖S j‖) ^ 2 = d.m⁻¹ ^ 2 * ‖S j‖ ^ 2 := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    linarith
  simp only [hsplit]
  calc ∑ j, ‖((d.m⁻¹ / 2 : ℝ) : ℂ) * (S j + star (S j)) + (X j : ℂ)‖ ^ 2 ≤
        ∑ j, (2 * d.m⁻¹ ^ 2 * ‖S j‖ ^ 2 + 2 * X j ^ 2) := Finset.sum_le_sum fun j _ => hstep j
    _ = 2 * d.m⁻¹ ^ 2 * (∑ j, ‖S j‖ ^ 2) + 2 * ∑ j, X j ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * d.m⁻¹ ^ 2 * (16 * C₀ ^ 2 * d.m * SV) + 2 * (2 * (1 + C₀ ^ 2) / d.m * SV) := by
        have := sq_nonneg d.m⁻¹
        nlinarith
    _ = (36 * C₀ ^ 2 + 4) / d.m * SV := by
        field_simp
        ring

/-! ### The row bounds (13.10) -/

/-- The noise coefficient of `𝓛` acting on a real test at a row:
`(d𝒩(j)f)_x = ∑_z 𝔪⁻¹(N_xz C̄_xz + C_xz N̄_xz)(f_x − f_z)` with `N = dC(j)` of (13.2). -/
private theorem loc_noiseLap {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) (j x z : Site l) :
    noiseCoef γ (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) p j =
      (((branchCl E γ Y ν p).m⁻¹ : ℝ) : ℂ) * (((branchCl E γ Y ν p).Nxi j x z +
        ((((branchCl E γ Y ν p).u j x).im + ((branchCl E γ Y ν p).u j z).im) / 2 : ℝ) *
          (branchCl E γ Y ν p).C x z) * star ((branchCl E γ Y ν p).C x z) +
        (branchCl E γ Y ν p).C x z * star ((branchCl E γ Y ν p).Nxi j x z +
        ((((branchCl E γ Y ν p).u j x).im + ((branchCl E γ Y ν p).u j z).im) / 2 : ℝ) *
          (branchCl E γ Y ν p).C x z)) := by
  have ⟨hγ, hY, _, hν, hp, _⟩ := hst
  rw [(loc_T0 hγ hY hν hp x z).2.1 j, (loc_resp hst j x z).2.2.2.2.1, loc_minv]

/-- (13.10) at a branch without gap: `E_s|(Γ⁻¹d𝒩f)_x|² ≲ b₂V_x(f)` and
`E_s|f*d𝒩g|² ≲ K⁻¹∑_x c_xV_x(f)V_x(g)` for real tests, `b₂ = ε^{2/3} + ε`. -/
theorem cl_row (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState E γ Y a C₀ 𝔟 ν U p →
    let d := branchCl E γ Y ν p
    let ε := d.J 0 / d.m
    (∀ (f : Site l → ℝ) (x : Site l),
      ∑ j, ‖(noiseM γ (branchLap E γ Y ν) p j *ᵥ fun i => (f i : ℂ)) x / (d.mass x : ℂ)‖ ^ 2 ≤
        C * (ε ^ (2 / 3 : ℝ) + ε) * d.varAt (fun i => (f i : ℂ)) x) ∧
    ∀ f h : Site l → ℝ,
      ∑ j, ‖(fun i => (f i : ℂ)) ⬝ᵥ (noiseM γ (branchLap E γ Y ν) p j *ᵥ fun i => (h i : ℂ))‖ ^ 2 ≤
        C / d.m * ∑ x, d.mass x * d.varAt (fun i => (f i : ℂ)) x *
          d.varAt (fun i => (h i : ℂ)) x := by
  obtain ⟨CW, hCW, hF⟩ := loc_facts C₀ a hC₀ ha
  refine ⟨16 * C₀ ^ 2 + 8 * CW + (36 * C₀ ^ 2 + 4), by positivity, ?_⟩
  intro l _ E γ Y 𝔟 ν U p hst d ε
  obtain ⟨hm, hc, hsym, hop, hCC, hrow, hdet, hS, hu, -, hM, hJ, hε⟩ :=
    hF l E γ Y 𝔟 ν U p hst
  have ⟨hγ, hY, _, hν, hp, _⟩ := hst
  have L := loc_lapM hγ hY hν hp
  have hP0 : ∀ x z, 0 ≤ d.P x z := fun x z => by
    rw [loc_P d hm hc]
    exact div_nonneg (sq_nonneg _) (mul_pos hm (hc x)).le
  have hV0 : ∀ (f : Site l → ℝ) x, 0 ≤ ∑ z, d.P x z * (f z - f x) ^ 2 := fun f x =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hP0 x z) (sq_nonneg _)
  refine ⟨fun f x => ?_, fun f h => ?_⟩
  · rw [loc_var]
    have e : ∀ j, (noiseM γ (branchLap E γ Y ν) p j *ᵥ fun i => (f i : ℂ)) x =
        ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) :
          ℂ) * d.C x z) * star (d.C x z) + d.C x z * star (d.Nxi j x z +
          ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z)) * ((f x : ℂ) - f z) :=
      fun j => by
        rw [loc_lapvec _ _ (L.1 j)]
        exact Finset.sum_congr rfl fun z _ => by rw [loc_noiseLap hst j x z]
    have h1 := loc_row1 d hCW.le hm hc hrow hS hu hM hJ hε f x
    simp only [← e] at h1
    have e2 : ∀ j, ‖(noiseM γ (branchLap E γ Y ν) p j *ᵥ fun i => (f i : ℂ)) x /
        (d.mass x : ℂ)‖ ^ 2 = ‖(noiseM γ (branchLap E γ Y ν) p j *ᵥ fun i => (f i : ℂ)) x‖ ^ 2 /
        d.mass x ^ 2 := fun j => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hc x).le, div_pow]
    simp only [e2, ← Finset.sum_div]
    have hx := hc x
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have hb : 0 ≤ (ε ^ (2 / 3 : ℝ) + ε) * (∑ z, d.P x z * (f z - f x) ^ 2) * d.mass x ^ 2 :=
      mul_nonneg (mul_nonneg (add_nonneg (Real.rpow_nonneg hε _) hε) (hV0 f x)) (sq_nonneg _)
    have : 0 ≤ 36 * C₀ ^ 2 + 4 := by positivity
    calc (16 * C₀ ^ 2 + 8 * CW) * d.mass x ^ 2 * (ε ^ (2 / 3 : ℝ) + ε) *
          ∑ z, d.P x z * (f z - f x) ^ 2 = (16 * C₀ ^ 2 + 8 * CW) *
          ((ε ^ (2 / 3 : ℝ) + ε) * (∑ z, d.P x z * (f z - f x) ^ 2) * d.mass x ^ 2) := by ring
      _ ≤ (16 * C₀ ^ 2 + 8 * CW + (36 * C₀ ^ 2 + 4)) *
          ((ε ^ (2 / 3 : ℝ) + ε) * (∑ z, d.P x z * (f z - f x) ^ 2) * d.mass x ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hb
      _ = _ := by ring
  · simp only [loc_var]
    have e : ∀ j, (fun i => (f i : ℂ)) ⬝ᵥ (noiseM γ (branchLap E γ Y ν) p j *ᵥ
        fun i => (h i : ℂ)) = (1 / 2 : ℂ) * ∑ x, ∑ z, ((d.m⁻¹ : ℝ) : ℂ) * ((d.Nxi j x z +
          ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) * d.C x z) * star (d.C x z) +
          d.C x z * star (d.Nxi j x z + ((((d.u j x).im + (d.u j z).im) / 2 : ℝ) : ℂ) *
          d.C x z)) * (((f x : ℂ) - f z) * ((h x : ℂ) - h z)) := fun j => by
      rw [loc_lapform _ _ (L.1 j) (fun x z => L.2.2.1 j x z)]
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by
        rw [loc_noiseLap hst j x z, mul_assoc]
    simp only [e]
    refine (loc_row2 d hm hc hsym hop hCC hdet hS f h).trans ?_
    have hSV : 0 ≤ (∑ x, d.mass x * (∑ z, d.P x z * (f z - f x) ^ 2) *
        ∑ z, d.P x z * (h z - h x) ^ 2) / d.m :=
      div_nonneg (Finset.sum_nonneg fun x _ =>
        mul_nonneg (mul_nonneg (hc x).le (hV0 f x)) (hV0 h x)) hm.le
    calc (36 * C₀ ^ 2 + 4) / d.m * ∑ x, d.mass x * (∑ z, d.P x z * (f z - f x) ^ 2) *
          ∑ z, d.P x z * (h z - h x) ^ 2 = (36 * C₀ ^ 2 + 4) * ((∑ x, d.mass x *
          (∑ z, d.P x z * (f z - f x) ^ 2) * ∑ z, d.P x z * (h z - h x) ^ 2) / d.m) := by ring
      _ ≤ (16 * C₀ ^ 2 + 8 * CW + (36 * C₀ ^ 2 + 4)) * ((∑ x, d.mass x *
          (∑ z, d.P x z * (f z - f x) ^ 2) * ∑ z, d.P x z * (h z - h x) ^ 2) / d.m) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hSV
      _ = _ := by ring

/-! ### Hilbert–Schmidt sums -/

/-- `‖PQ‖_HS ≤ ‖P‖‖Q‖_HS`. -/
private theorem loc_hs_left {P : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hP : OpNormLe P t)
    (Q : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, ‖(P * Q) x z‖ ^ 2 ≤ t ^ 2 * ∑ x, ∑ z, ‖Q x z‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x z => ‖Q x z‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have := hP (fun k => Q k z)
  simp only [mulVec, dotProduct] at this
  simpa only [Matrix.mul_apply] using this

/-- `‖QP‖_HS ≤ ‖Pᵀ‖‖Q‖_HS`. -/
private theorem loc_hs_right {P : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hP : OpNormLe Pᵀ t)
    (Q : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, ‖(Q * P) x z‖ ^ 2 ≤ t ^ 2 * ∑ x, ∑ z, ‖Q x z‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have := hP (fun k => Q x k)
  simp only [mulVec, dotProduct, transpose_apply] at this
  refine le_of_eq_of_le ?_ this
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_apply]
  simp only [mul_comm]

/-- Cauchy–Schwarz for sums over a finite type, in the form used for the forms. -/
private theorem loc_cs_fin {κ : Type*} [Fintype κ] (X Y : κ → ℂ) {s t Φ : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hΦ : 0 ≤ Φ) (hX : ∑ k, ‖X k‖ ^ 2 ≤ s ^ 2 * Φ)
    (hY : ∑ k, ‖Y k‖ ^ 2 ≤ t ^ 2 * Φ) : ‖∑ k, X k * Y k‖ ≤ s * t * Φ := by
  have h := loc_ccs Finset.univ X Y
  have h2 : ‖∑ k, X k * Y k‖ ^ 2 ≤ (s * t * Φ) ^ 2 := by
    refine h.trans ?_
    calc (∑ k, ‖X k‖ ^ 2) * ∑ k, ‖Y k‖ ^ 2 ≤ (s ^ 2 * Φ) * (t ^ 2 * Φ) :=
          mul_le_mul hX hY (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (s * t * Φ) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2

/-- Cauchy–Schwarz for double sums. -/
private theorem loc_cs2 (X Y : Site l → Site l → ℂ) {s t Φ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hΦ : 0 ≤ Φ) (hX : ∑ x, ∑ z, ‖X x z‖ ^ 2 ≤ s ^ 2 * Φ)
    (hY : ∑ x, ∑ z, ‖Y x z‖ ^ 2 ≤ t ^ 2 * Φ) :
    ‖∑ x, ∑ z, X x z * Y x z‖ ≤ s * t * Φ := by
  simp only [← Fintype.sum_prod_type'] at hX hY ⊢
  exact loc_cs_fin (fun q : Site l × Site l => X q.1 q.2) (fun q => Y q.1 q.2) hs ht hΦ hX hY

/-- Cauchy–Schwarz for triple sums. -/
private theorem loc_cs3 (X Y : Site l → Site l → Site l → ℂ) {s t Φ : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hΦ : 0 ≤ Φ) (hX : ∑ i, ∑ x, ∑ z, ‖X i x z‖ ^ 2 ≤ s ^ 2 * Φ)
    (hY : ∑ i, ∑ x, ∑ z, ‖Y i x z‖ ^ 2 ≤ t ^ 2 * Φ) :
    ‖∑ i, ∑ x, ∑ z, X i x z * Y i x z‖ ≤ s * t * Φ := by
  simp only [← Fintype.sum_prod_type'] at hX hY ⊢
  exact loc_cs_fin (fun q : Site l × Site l × Site l => X q.1 q.2.1 q.2.2)
    (fun q => Y q.1 q.2.1 q.2.2) hs ht hΦ hX hY

/-- A white noise `η` (`∑ᵢ|∑ₖ ρₖ ηᵢₖ|² ≤ K𝔪⁻¹∑ₖ|ρₖ|²/cₖ`) acts on Hilbert–Schmidt sums:
`∑ᵢ‖M[ηᵢ]C‖²_HS ≤ K‖M‖²_HS` and `∑ᵢ‖C[ηᵢ]M‖²_HS ≤ K‖M‖²_HS`. -/
private theorem loc_hs_white (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (η : Site l → Site l → ℂ) {K : ℝ}
    (hη : ∀ ρ : Site l → ℂ, ∑ i, ‖∑ k, ρ k * η i k‖ ^ 2 ≤ K / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k)
    (M : Matrix (Site l) (Site l) ℂ) :
    ∑ i, ∑ x, ∑ z, ‖∑ k, M x k * η i k * d.C k z‖ ^ 2 ≤ K * ∑ x, ∑ z, ‖M x z‖ ^ 2 ∧
      ∑ i, ∑ x, ∑ z, ‖∑ k, d.C x k * η i k * M k z‖ ^ 2 ≤ K * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
  have hcol : ∀ k, ∑ x, ‖d.C x k‖ ^ 2 = d.m * d.mass k := fun k => by
    rw [← hrow k]
    exact Finset.sum_congr rfl fun x _ => by rw [hsym]
  constructor
  · rw [Finset.sum_comm]
    calc ∑ x, ∑ i, ∑ z, ‖∑ k, M x k * η i k * d.C k z‖ ^ 2 =
          ∑ x, ∑ z, ∑ i, ‖∑ k, (M x k * d.C k z) * η i k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by
            congr 2
            exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ x, ∑ z, K / d.m * ∑ k, ‖M x k * d.C k z‖ ^ 2 / d.mass k :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hη _
      _ = K * ∑ x, ∑ k, ‖M x k‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [norm_mul, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, hrow k]
          have := (hc k).ne'
          have := hm.ne'
          field_simp
  · rw [Finset.sum_comm]
    calc ∑ x, ∑ i, ∑ z, ‖∑ k, d.C x k * η i k * M k z‖ ^ 2 =
          ∑ x, ∑ z, ∑ i, ‖∑ k, (d.C x k * M k z) * η i k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by
            congr 2
            exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ x, ∑ z, K / d.m * ∑ k, ‖d.C x k * M k z‖ ^ 2 / d.mass k :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hη _
      _ = ∑ x, ∑ z, ∑ k, K / d.m * (‖d.C x k‖ ^ 2 * ‖M k z‖ ^ 2 / d.mass k) := by
          simp only [Finset.mul_sum, norm_mul, mul_pow]
      _ = ∑ k, ∑ z, ∑ x, K / d.m * (‖d.C x k‖ ^ 2 * ‖M k z‖ ^ 2 / d.mass k) := by
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = K * ∑ k, ∑ z, ‖M k z‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have e : ∑ x, K / d.m * (‖d.C x k‖ ^ 2 * ‖M k z‖ ^ 2 / d.mass k) =
              K / d.m * (‖M k z‖ ^ 2 / d.mass k) * ∑ x, ‖d.C x k‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
          rw [e, hcol k]
          have := (hc k).ne'
          have := hm.ne'
          field_simp

/-- `‖u + v‖²_HS ≤ 2‖u‖²_HS + 2‖v‖²_HS` for triple sums. -/
private theorem loc_hs_add (X Y : Site l → Site l → Site l → ℂ) :
    ∑ i, ∑ x, ∑ z, ‖X i x z + Y i x z‖ ^ 2 ≤
      2 * (∑ i, (∑ x, (∑ z, ‖X i x z‖ ^ 2))) + 2 * ∑ i, ∑ x, ∑ z, ‖Y i x z‖ ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
    loc_sq_add _ _

/-- `F_xz(C[η]C)_xz = (M[η]C)_xz + (C[η]M)_xz` for `M_xz = F_xzC_xz`, `F_xz = f_x − f_z`. -/
private theorem loc_Fsplit (d : RespData l) (f : Site l → ℝ) (η : Site l → ℂ) (x z : Site l) :
    ((f x - f z : ℝ) : ℂ) * (d.C * diagonal η * d.C) x z =
      (∑ k, ((f x - f k : ℝ) : ℂ) * d.C x k * η k * d.C k z) +
        ∑ k, d.C x k * η k * (((f k - f z : ℝ) : ℂ) * d.C k z) := by
  rw [loc_mdm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- `Z` is white: `∑ⱼ|∑ₖ ρₖ Z(j)ₖ|² = 𝔪⁻¹∑ₖ|ρₖ|²/cₖ`. -/
private theorem loc_Zwhite (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (ρ : Site l → ℂ) :
    ∑ j, ‖∑ k, ρ k * d.Zdir j k‖ ^ 2 ≤ 1 / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k := by
  refine le_of_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RespData.Zdir, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
    one_pow, Real.sq_sqrt (mul_pos hm (hc j)).le]
  have := (hc j).ne'
  have := hm.ne'
  field_simp

/-- The Hilbert–Schmidt sum of `F∘(C[η]C)` for a white noise `η` with constant `K`:
`∑ᵢ‖F∘(C[ηᵢ]C)‖²_HS ≤ 4K‖M‖²_HS`. -/
private theorem loc_hs_FN (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (f : Site l → ℝ) (η : Site l → Site l → ℂ) {K : ℝ}
    (hη : ∀ ρ : Site l → ℂ, ∑ i, ‖∑ k, ρ k * η i k‖ ^ 2 ≤ K / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k) :
    ∑ i, ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * (d.C * diagonal (η i) * d.C) x z‖ ^ 2 ≤
      4 * K * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  set M : Matrix (Site l) (Site l) ℂ := of fun x z => ((f x - f z : ℝ) : ℂ) * d.C x z with hM
  have h := loc_hs_white d hm hc hsym hrow η hη M
  simp only [loc_Fsplit]
  refine (loc_hs_add _ _).trans ?_
  have e1 : ∀ i x z, ∑ k, ((f x - f k : ℝ) : ℂ) * d.C x k * η i k * d.C k z =
      ∑ k, M x k * η i k * d.C k z := fun i x z => by simp [hM]
  have e2 : ∀ i x z, ∑ k, d.C x k * η i k * (((f k - f z : ℝ) : ℂ) * d.C k z) =
      ∑ k, d.C x k * η i k * M k z := fun i x z => by simp [hM]
  have e3 : ∑ x, ∑ z, ‖M x z‖ ^ 2 = ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
    simp [hM]
  simp only [e1, e2]
  rw [← e3]
  linarith [h.1, h.2]

/-- For a noise with `∑ᵢ|ηᵢₖ|² ≤ s` at every site: `∑ᵢ‖F∘(C[ηᵢ]C)‖²_HS ≤ 4s‖M‖²_HS`. -/
private theorem loc_hs_Fu (d : RespData l) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (f : Site l → ℝ) (η : Site l → Site l → ℂ) {s : ℝ}
    (hη : ∀ k, ∑ i, ‖η i k‖ ^ 2 ≤ s) :
    ∑ i, ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * (d.C * diagonal (η i) * d.C) x z‖ ^ 2 ≤
      4 * s * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  set M : Matrix (Site l) (Site l) ℂ := of fun x z => ((f x - f z : ℝ) : ℂ) * d.C x z with hM
  have hCT : d.Cᵀ = d.C := by
    ext a b
    rw [transpose_apply, hsym]
  have hopT : OpNormLe d.Cᵀ 1 := by rw [hCT]; exact hop
  have hdiag : ∀ (i : Site l) (N : Matrix (Site l) (Site l) ℂ),
      ∑ x, ∑ z, ‖(N * diagonal (η i)) x z‖ ^ 2 = ∑ x, ∑ z, ‖N x z‖ ^ 2 * ‖η i z‖ ^ 2 :=
    fun i N => by simp only [mul_diagonal, norm_mul, mul_pow]
  have hdiag' : ∀ (i : Site l) (N : Matrix (Site l) (Site l) ℂ),
      ∑ x, ∑ z, ‖(diagonal (η i) * N) x z‖ ^ 2 = ∑ x, ∑ z, ‖η i x‖ ^ 2 * ‖N x z‖ ^ 2 :=
    fun i N => by simp only [diagonal_mul, norm_mul, mul_pow]
  have hΦ0 : ∀ x z, 0 ≤ ‖M x z‖ ^ 2 := fun _ _ => sq_nonneg _
  have h1 : ∑ i, ∑ x, ∑ z, ‖∑ k, M x k * η i k * d.C k z‖ ^ 2 ≤ s * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
    calc _ = ∑ i, ∑ x, ∑ z, ‖(M * diagonal (η i) * d.C) x z‖ ^ 2 := by
          simp only [loc_mdm]
      _ ≤ ∑ i, 1 ^ 2 * ∑ x, ∑ z, ‖(M * diagonal (η i)) x z‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => loc_hs_right hopT _
      _ = ∑ x, ∑ z, ‖M x z‖ ^ 2 * ∑ i, ‖η i z‖ ^ 2 := by
          simp only [one_pow, one_mul, hdiag, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
      _ ≤ ∑ x, ∑ z, ‖M x z‖ ^ 2 * s := Finset.sum_le_sum fun x _ => Finset.sum_le_sum
          fun z _ => mul_le_mul_of_nonneg_left (hη z) (hΦ0 x z)
      _ = s * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have h2 : ∑ i, ∑ x, ∑ z, ‖∑ k, d.C x k * η i k * M k z‖ ^ 2 ≤ s * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
    calc _ = ∑ i, ∑ x, ∑ z, ‖(d.C * (diagonal (η i) * M)) x z‖ ^ 2 := by
          simp only [← Matrix.mul_assoc, loc_mdm]
      _ ≤ ∑ i, 1 ^ 2 * ∑ x, ∑ z, ‖(diagonal (η i) * M) x z‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => loc_hs_left hop _
      _ = ∑ x, ∑ z, ‖M x z‖ ^ 2 * ∑ i, ‖η i x‖ ^ 2 := by
          simp only [one_pow, one_mul, hdiag', Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ x, ∑ z, ‖M x z‖ ^ 2 * s := Finset.sum_le_sum fun x _ => Finset.sum_le_sum
          fun z _ => mul_le_mul_of_nonneg_left (hη x) (hΦ0 x z)
      _ = s * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  simp only [loc_Fsplit]
  refine (loc_hs_add _ _).trans ?_
  have e1 : ∀ i x z, ∑ k, ((f x - f k : ℝ) : ℂ) * d.C x k * η i k * d.C k z =
      ∑ k, M x k * η i k * d.C k z := fun i x z => by simp [hM]
  have e2 : ∀ i x z, ∑ k, d.C x k * η i k * (((f k - f z : ℝ) : ℂ) * d.C k z) =
      ∑ k, d.C x k * η i k * M k z := fun i x z => by simp [hM]
  have e3 : ∑ x, ∑ z, ‖M x z‖ ^ 2 = ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
    simp [hM]
  simp only [e1, e2]
  rw [← e3]
  linarith

/-! ### The remainder of (13.11) -/

omit [NeZero l] in
/-- `‖F·C‖² = F²|C|²` entrywise. -/
private theorem loc_Mnorm (f : Site l → ℝ) (c : ℂ) (x z : Site l) :
    ‖((f x - f z : ℝ) : ℂ) * c‖ ^ 2 = (f x - f z) ^ 2 * ‖c‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The `v`-part of the remainder: `|∑F²(Im v_x + Im v_z)|C|²| ≤ 2‖v‖_∞‖M‖²_HS`. -/
private theorem loc_R2 (d : RespData l) (f : Site l → ℝ) :
    ‖∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
      ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ)‖ ≤
      2 * supNorm d.v * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hv : ∀ x, |(d.v x).im| ≤ supNorm d.v := fun x =>
    (Complex.abs_im_le_norm _).trans (le_ciSup (f := fun x => ‖d.v x‖)
      (Finite.bddAbove_range _) x)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [loc_Mnorm, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg ‖d.C x z‖)]
  have h1 : |(d.v x).im + (d.v z).im| ≤ 2 * supNorm d.v :=
    (abs_add_le _ _).trans (by linarith [hv x, hv z])
  have h2 : 0 ≤ (f x - f z) ^ 2 * ‖d.C x z‖ ^ 2 := by positivity
  nlinarith

/-- The cross part of the remainder: `|∑F²∑ᵢ w_{ix}w_{iz}|C|²| ≤ s‖M‖²_HS` when
`∑ᵢ|u(i)_x|² ≤ s`. -/
private theorem loc_R3 (d : RespData l) (f : Site l → ℝ) {s : ℝ}
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) :
    ‖∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
      (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ)‖ ≤
      s * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hw : ∀ y, ∑ i, (d.u i y).im ^ 2 ≤ s := fun y =>
    (Finset.sum_le_sum fun j _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2).trans (hu y)
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hw 0)
  have hww : ∀ x z, |∑ i, (d.u i x).im * (d.u i z).im| ≤ s := fun x z => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (d.u i x).im)
      (fun i => (d.u i z).im)
    have h2 : (∑ i, (d.u i x).im * (d.u i z).im) ^ 2 ≤ s ^ 2 := by
      refine h.trans ?_
      have := hw x
      have := hw z
      have h0 : 0 ≤ ∑ i, (d.u i z).im ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith
    exact (sq_le_sq₀ (abs_nonneg _) hs).1 (by rw [sq_abs]; exact h2)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [loc_Mnorm, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg ‖d.C x z‖)]
  have h2 : 0 ≤ (f x - f z) ^ 2 * ‖d.C x z‖ ^ 2 := by positivity
  have := hww x z
  nlinarith

/-- `Im u` against a Hilbert–Schmidt sum: `∑ᵢ‖(w_{ix} + w_{iz})M_xz‖² ≤ 4s‖M‖²_HS`. -/
private theorem loc_hs_w (d : RespData l) {s : ℝ}
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (M : Site l → Site l → ℂ) :
    ∑ i, ∑ x, ∑ z, ‖((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) * M x z‖ ^ 2 ≤
      4 * s * ∑ x, ∑ z, ‖M x z‖ ^ 2 := by
  have hw : ∀ y, ∑ i, (d.u i y).im ^ 2 ≤ s := fun y =>
    (Finset.sum_le_sum fun j _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2).trans (hu y)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ∑ i, ((d.u i x).im + (d.u i z).im) ^ 2 ≤
        ∑ i, (2 * (d.u i x).im ^ 2 + 2 * (d.u i z).im ^ 2) :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg ((d.u i x).im - (d.u i z).im)]
    _ = 2 * (∑ i, (d.u i x).im ^ 2) + 2 * ∑ i, (d.u i z).im ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * s := by linarith [hw x, hw z]

/-- Reordering a triple sum. -/
private theorem loc_sum3 {β : Type*} [AddCommMonoid β] (g : Site l → Site l → Site l → β) :
    ∑ x, ∑ z, ∑ i, g i x z = ∑ i, ∑ x, ∑ z, g i x z := by
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]

/-- The `Im u × N` part of the remainder:
`|∑F²∑ᵢ(w_{ix} + w_{iz})(N(i)C̄ + CN̄(i))| ≤ 8C₀√s‖M‖²_HS`. -/
private theorem loc_R4 (d : RespData l) {C₀ s : ℝ} (hC₀ : 0 ≤ C₀) (hm : 0 < d.m)
    (hc : ∀ x, 0 < d.mass x) (hsym : ∀ x z, d.C z x = d.C x z)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hS : L2cLe d.mass d.S C₀)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (f : Site l → ℝ) :
    ‖∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
      (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z))‖ ≤
      8 * C₀ * Real.sqrt s * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu 0)
  set Φ := ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set W : Site l → Site l → Site l → ℂ := fun i x z => ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ)
    with hW
  set Mm : Site l → Site l → ℂ := fun x z => ((f x - f z : ℝ) : ℂ) * d.C x z with hMm
  set G : Site l → Site l → Site l → ℂ := fun i x z => ((f x - f z : ℝ) : ℂ) * d.Nxi i x z
    with hG
  have e : ∀ x z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
      (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z)) =
      ∑ i, (W i x z * star (Mm x z) * G i x z + W i x z * Mm x z * star (G i x z)) :=
    fun x z => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hW, hMm, hG, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
  simp only [e, Finset.sum_add_distrib]
  rw [loc_sum3 (fun i x z => W i x z * star (Mm x z) * G i x z),
    loc_sum3 (fun i x z => W i x z * Mm x z * star (G i x z))]
  have hX1 : ∑ i, ∑ x, ∑ z, ‖W i x z * star (Mm x z)‖ ^ 2 ≤ (2 * Real.sqrt s) ^ 2 * Φ := by
    have h := loc_hs_w d hu (fun x z => star (Mm x z))
    simp only [norm_star] at h
    rw [mul_pow, Real.sq_sqrt hs]
    simpa only [hMm] using h.trans_eq (by ring)
  have hX2 : ∑ i, ∑ x, ∑ z, ‖W i x z * Mm x z‖ ^ 2 ≤ (2 * Real.sqrt s) ^ 2 * Φ := by
    have h := loc_hs_w d hu Mm
    rw [mul_pow, Real.sq_sqrt hs]
    simpa only [hMm] using h.trans_eq (by ring)
  have hY : ∑ i, ∑ x, ∑ z, ‖G i x z‖ ^ 2 ≤ (2 * C₀) ^ 2 * Φ := by
    have h := loc_hs_FN d hm hc hsym hrow f d.ξ (K := C₀ ^ 2) (fun ρ => loc_white d hm hc hS ρ)
    have e2 : ∀ i x z, ‖G i x z‖ = ‖((f x - f z : ℝ) : ℂ) * (d.C * diagonal (d.ξ i) * d.C) x z‖ :=
      fun i x z => by simp only [hG, RespData.Nxi, Matrix.neg_apply, mul_neg, norm_neg]
    simp only [e2]
    exact h.trans_eq (by ring)
  have hY' : ∑ i, ∑ x, ∑ z, ‖star (G i x z)‖ ^ 2 ≤ (2 * C₀) ^ 2 * Φ := by
    simpa only [norm_star] using hY
  have h1 := loc_cs3 _ _ (by positivity) (by positivity) hΦ0 hX1 hY
  have h2 := loc_cs3 _ _ (by positivity) (by positivity) hΦ0 hX2 hY'
  refine (norm_add_le _ _).trans ?_
  have := Real.sqrt_nonneg s
  linarith

/-- The `N(j)` part of the remainder: `|∑F²∑ⱼ(|N(j)|² − |N⁰(j)|²)| ≤ (8√s + 4s)‖M‖²_HS`. -/
private theorem loc_R5 (d : RespData l) {s : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hdet : IsUnit (1 - d.Qd).det)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (f : Site l → ℝ) :
    ‖∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ j, (d.Nxi j x z * star (d.Nxi j x z) -
      d.N0 j x z * star (d.N0 j x z))‖ ≤
      (8 * Real.sqrt s + 4 * s) * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu 0)
  set Φ := ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set G0 : Site l → Site l → Site l → ℂ := fun j x z => ((f x - f z : ℝ) : ℂ) * d.N0 j x z
    with hG0
  set G1 : Site l → Site l → Site l → ℂ := fun j x z =>
    ((f x - f z : ℝ) : ℂ) * (d.C * diagonal (d.u j) * d.C) x z with hG1
  have hN : ∀ j x z, d.Nxi j x z = d.N0 j x z + (d.C * diagonal (d.u j) * d.C) x z :=
    fun j x z => by
      simp only [RespData.Nxi, RespData.N0, Matrix.neg_apply, loc_mdm]
      rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [loc_u_eq d hdet]
      ring
  have e : ∀ x z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ j, (d.Nxi j x z * star (d.Nxi j x z) -
      d.N0 j x z * star (d.N0 j x z)) = ∑ j, (G0 j x z * star (G1 j x z) +
        G1 j x z * star (G0 j x z) + G1 j x z * star (G1 j x z)) := fun x z => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hG0, hG1, hN, star_mul', star_add, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  simp only [e, Finset.sum_add_distrib]
  rw [loc_sum3 (fun j x z => G0 j x z * star (G1 j x z)),
    loc_sum3 (fun j x z => G1 j x z * star (G0 j x z)),
    loc_sum3 (fun j x z => G1 j x z * star (G1 j x z))]
  have hX0 : ∑ j, ∑ x, ∑ z, ‖G0 j x z‖ ^ 2 ≤ 2 ^ 2 * Φ := by
    have h := loc_hs_FN d hm hc hsym hrow f d.Zdir (K := 1) (fun ρ => loc_Zwhite d hm hc ρ)
    have e2 : ∀ j x z, ‖G0 j x z‖ =
        ‖((f x - f z : ℝ) : ℂ) * (d.C * diagonal (d.Zdir j) * d.C) x z‖ :=
      fun j x z => by simp only [hG0, RespData.N0, Matrix.neg_apply, mul_neg, norm_neg]
    simp only [e2]
    exact h.trans_eq (by ring)
  have hX1 : ∑ j, ∑ x, ∑ z, ‖G1 j x z‖ ^ 2 ≤ (2 * Real.sqrt s) ^ 2 * Φ := by
    have h := loc_hs_Fu d hsym hop f d.u hu
    rw [mul_pow, Real.sq_sqrt hs]
    exact h.trans_eq (by ring)
  have hX0' : ∑ j, ∑ x, ∑ z, ‖star (G0 j x z)‖ ^ 2 ≤ 2 ^ 2 * Φ := by
    simpa only [norm_star] using hX0
  have hX1' : ∑ j, ∑ x, ∑ z, ‖star (G1 j x z)‖ ^ 2 ≤ (2 * Real.sqrt s) ^ 2 * Φ := by
    simpa only [norm_star] using hX1
  have h1 := loc_cs3 _ _ (by norm_num) (by positivity) hΦ0 hX0 hX1'
  have h2 := loc_cs3 _ _ (by positivity) (by norm_num) hΦ0 hX1 hX0'
  have h3 : ‖∑ j, ∑ x, ∑ z, G1 j x z * star (G1 j x z)‖ ≤ 4 * s * Φ := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (hX1.trans_eq (by rw [mul_pow, Real.sq_sqrt hs]; ring))
    refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)))
    rw [norm_mul, norm_star, sq]
  refine (norm_add_le _ _).trans ?_
  have h4 := norm_add_le (∑ j, ∑ x, ∑ z, G0 j x z * star (G1 j x z))
    (∑ j, ∑ x, ∑ z, G1 j x z * star (G0 j x z))
  have := Real.sqrt_nonneg s
  nlinarith

/-- The trace form of a sandwiched Hilbert–Schmidt pairing:
`∑_{x,z}(CXC)_xz M̄_xz = ∑_{k,l} X_kl (CMᴴC)_lk`. -/
private theorem loc_trace (C X M : Matrix (Site l) (Site l) ℂ) :
    ∑ x, ∑ z, (C * X * C) x z * star (M x z) = ∑ k, ∑ l, X k l * (C * Mᴴ * C) l k := by
  have e1 : ∑ x, ∑ z, (C * X * C) x z * star (M x z) = (C * X * C * Mᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := C * X * C), conjTranspose_apply]
  have e2 : ∑ k, ∑ l, X k l * (C * Mᴴ * C) l k = (X * (C * Mᴴ * C)).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := X)]
  rw [e1, e2]
  calc (C * X * C * Mᴴ).trace = (Mᴴ * (C * X * C)).trace := Matrix.trace_mul_comm _ _
    _ = (C * (Mᴴ * C * X)).trace := by
        rw [show Mᴴ * (C * X * C) = Mᴴ * C * X * C by simp only [Matrix.mul_assoc]]
        exact Matrix.trace_mul_comm _ _
    _ = (X * (C * Mᴴ * C)).trace := by
        rw [show C * (Mᴴ * C * X) = C * Mᴴ * C * X by simp only [Matrix.mul_assoc]]
        exact Matrix.trace_mul_comm _ _

/-- The `B` part of the drift pairing:
`|∑_{x,z}(C(F∘B)C)_xz M̄_xz| ≤ (s + 2√s)‖M‖²_HS`. -/
private theorem loc_T (d : RespData l) {s : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (f : Site l → ℝ) :
    ‖∑ x, ∑ z, (d.C * (of fun k l => ((f k - f l : ℝ) : ℂ) * d.B k l) * d.C) x z *
      star (((f x - f z : ℝ) : ℂ) * d.C x z)‖ ≤
      (s + 2 * Real.sqrt s) * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu 0)
  set M : Matrix (Site l) (Site l) ℂ := of fun x z => ((f x - f z : ℝ) : ℂ) * d.C x z with hM
  set Φ := ∑ x, ∑ z, ‖M x z‖ ^ 2 with hΦ
  have hΦe : ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 = Φ := by simp [hΦ, hM]
  rw [hΦe]
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCT : d.Cᵀ = d.C := by
    ext a b
    rw [transpose_apply, hsym]
  have hopT : OpNormLe d.Cᵀ 1 := by rw [hCT]; exact hop
  have hcol : ∀ k, ∑ x, ‖d.C x k‖ ^ 2 = d.m * d.mass k := fun k => by
    rw [← hrow k]
    exact Finset.sum_congr rfl fun x _ => by rw [hsym]
  set V := d.C * Mᴴ * d.C with hV
  have hMH : ∑ x, ∑ z, ‖Mᴴ x z‖ ^ 2 = Φ := by
    simp only [conjTranspose_apply, norm_star]
    exact Finset.sum_comm
  have hCM : ∑ x, ∑ z, ‖(d.C * Mᴴ) x z‖ ^ 2 ≤ Φ := by
    have := loc_hs_left hop Mᴴ
    rw [hMH, one_pow, one_mul] at this
    exact this
  have hMC : ∑ x, ∑ z, ‖(Mᴴ * d.C) x z‖ ^ 2 ≤ Φ := by
    have := loc_hs_right hopT Mᴴ
    rw [hMH, one_pow, one_mul] at this
    exact this
  have hVV : ∑ x, ∑ z, ‖V x z‖ ^ 2 ≤ Φ := by
    have := loc_hs_right hopT (d.C * Mᴴ)
    rw [one_pow, one_mul] at this
    exact this.trans hCM
  have eT : ∑ x, ∑ z, (d.C * (of fun k l => ((f k - f l : ℝ) : ℂ) * d.B k l) * d.C) x z *
      star (((f x - f z : ℝ) : ℂ) * d.C x z) =
      ∑ k, ∑ l, (of fun k l => ((f k - f l : ℝ) : ℂ) * d.B k l) k l * V l k :=
    loc_trace d.C _ M
  rw [eT]
  -- the entries of `F∘B`
  have hB : ∀ k l, ((f k - f l : ℝ) : ℂ) * d.B k l =
      (∑ j, d.u j k * d.u j l) * M k l - (d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ)) *
        M k l - (d.u l k * ((1 / Real.sqrt (d.m * d.mass l) : ℝ) : ℂ)) * M k l := fun k l => by
    simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Finset.sum_sub_distrib, hM, of_apply, RespData.Zdir]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have e : ∑ x, d.u x k * d.C k l * d.u x l = (∑ j, d.u j k * d.u j l) * d.C k l := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    ring
  simp only [of_apply, hB, sub_mul, Finset.sum_sub_distrib]
  -- the three pairings
  have h1 : ‖∑ k, ∑ l, (∑ j, d.u j k * d.u j l) * M k l * V l k‖ ≤ s * 1 * Φ := by
    refine loc_cs2 (fun k l => (∑ j, d.u j k * d.u j l) * M k l) (fun k l => V l k) hs
      zero_le_one hΦ0 ?_ ?_
    · rw [hΦ, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h := loc_ccs Finset.univ (fun j => d.u j k) (fun j => d.u j l)
      have := hu k
      have := hu l
      have h0 : 0 ≤ ∑ j, ‖d.u j l‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    · rw [one_pow, one_mul, Finset.sum_comm]
      exact hVV
  have h2 : ‖∑ k, ∑ l, M k l * (d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) * V l k)‖ ≤
      1 * Real.sqrt s * Φ := by
    refine loc_cs2 M _ zero_le_one (Real.sqrt_nonneg _) hΦ0 (by rw [one_pow, one_mul]) ?_
    rw [Real.sq_sqrt hs]
    have hV : ∀ k l, ‖V l k‖ ^ 2 ≤ (∑ x, ‖(d.C * Mᴴ) l x‖ ^ 2) * (d.m * d.mass k) :=
      fun k l => by
        have := loc_ccs Finset.univ (fun x => (d.C * Mᴴ) l x) (fun x => d.C x k)
        rw [hV, Matrix.mul_apply (M := d.C * Mᴴ)]
        rw [hcol k] at this
        exact this
    calc ∑ k, ∑ l, ‖d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) * V l k‖ ^ 2 ≤
          ∑ k, ∑ l, ‖d.u k l‖ ^ 2 * ∑ x, ‖(d.C * Mᴴ) l x‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
            rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), div_pow, one_pow,
              Real.sq_sqrt (mul_pos hm (hc k)).le]
            have h0 := mul_pos hm (hc k)
            calc ‖d.u k l‖ ^ 2 * (1 / (d.m * d.mass k)) * ‖V l k‖ ^ 2 ≤
                  ‖d.u k l‖ ^ 2 * (1 / (d.m * d.mass k)) *
                    ((∑ x, ‖(d.C * Mᴴ) l x‖ ^ 2) * (d.m * d.mass k)) :=
                  mul_le_mul_of_nonneg_left (hV k l) (by positivity)
              _ = _ := by
                have := (hc k).ne'
                have := hm.ne'
                field_simp
      _ = ∑ l, (∑ x, ‖(d.C * Mᴴ) l x‖ ^ 2) * ∑ k, ‖d.u k l‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ l, (∑ x, ‖(d.C * Mᴴ) l x‖ ^ 2) * s := Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (hu l) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ s * Φ := by
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hCM hs
  have h3 : ‖∑ k, ∑ l, M k l * (d.u l k * ((1 / Real.sqrt (d.m * d.mass l) : ℝ) : ℂ) * V l k)‖ ≤
      1 * Real.sqrt s * Φ := by
    refine loc_cs2 M _ zero_le_one (Real.sqrt_nonneg _) hΦ0 (by rw [one_pow, one_mul]) ?_
    rw [Real.sq_sqrt hs]
    have hV : ∀ k l, ‖V l k‖ ^ 2 ≤ (d.m * d.mass l) * ∑ z, ‖(Mᴴ * d.C) z k‖ ^ 2 :=
      fun k l => by
        have := loc_ccs Finset.univ (fun z => d.C l z) (fun z => (Mᴴ * d.C) z k)
        rw [hV, Matrix.mul_assoc, Matrix.mul_apply (M := d.C)]
        rw [hrow l] at this
        exact this
    calc ∑ k, ∑ l, ‖d.u l k * ((1 / Real.sqrt (d.m * d.mass l) : ℝ) : ℂ) * V l k‖ ^ 2 ≤
          ∑ k, ∑ l, ‖d.u l k‖ ^ 2 * ∑ z, ‖(Mᴴ * d.C) z k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
            rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), div_pow, one_pow,
              Real.sq_sqrt (mul_pos hm (hc l)).le]
            have h0 := mul_pos hm (hc l)
            calc ‖d.u l k‖ ^ 2 * (1 / (d.m * d.mass l)) * ‖V l k‖ ^ 2 ≤
                  ‖d.u l k‖ ^ 2 * (1 / (d.m * d.mass l)) *
                    ((d.m * d.mass l) * ∑ z, ‖(Mᴴ * d.C) z k‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left (hV k l) (by positivity)
              _ = _ := by
                have := (hc l).ne'
                have := hm.ne'
                field_simp
      _ = ∑ k, (∑ z, ‖(Mᴴ * d.C) z k‖ ^ 2) * ∑ l, ‖d.u l k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ k, (∑ z, ‖(Mᴴ * d.C) z k‖ ^ 2) * s := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hu k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ s * Φ := by
          rw [← Finset.sum_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq Finset.sum_comm) hMC) hs
  have e2 : ∀ k l, d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) * M k l * V l k =
      M k l * (d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) * V l k) :=
    fun k l => by ring
  have e3 : ∀ k l, d.u l k * ((1 / Real.sqrt (d.m * d.mass l) : ℝ) : ℂ) * M k l * V l k =
      M k l * (d.u l k * ((1 / Real.sqrt (d.m * d.mass l) : ℝ) : ℂ) * V l k) :=
    fun k l => by ring
  simp only [e2, e3]
  refine (norm_sub_le _ _).trans ?_
  have h4 := norm_sub_le (∑ k, ∑ l, (∑ j, d.u j k * d.u j l) * M k l * V l k)
    (∑ k, ∑ l, M k l * (d.u k l * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) * V l k))
  linarith

/-- The `𝒱` part of the remainder:
`|∑F²((C𝒱C)C̄ + C(C𝒱C)‾)| ≤ 2(2t + s + 2√s)‖M‖²_HS` for `‖𝒱‖ ≤ t`. -/
private theorem loc_R1 (d : RespData l) {s t : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (ht : 0 ≤ t) (hVc : OpNormLe d.Vc t) (f : Site l → ℝ) :
    ‖∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
      d.C x z * star ((d.C * d.Vc * d.C) x z))‖ ≤
      2 * (2 * t + s + 2 * Real.sqrt s) * ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 := by
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu 0)
  set M : Matrix (Site l) (Site l) ℂ := of fun x z => ((f x - f z : ℝ) : ℂ) * d.C x z with hM
  set Φ := ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hΦM : ∑ x, ∑ z, ‖M x z‖ ^ 2 = Φ := by simp [hΦ, hM]
  set X : Matrix (Site l) (Site l) ℂ := of fun k l => ((f k - f l : ℝ) : ℂ) * d.B k l with hX
  set Q := ∑ x, ∑ z, (((f x - f z : ℝ) : ℂ) * (d.C * d.Vc * d.C) x z) *
    star (((f x - f z : ℝ) : ℂ) * d.C x z) with hQ
  have hR : ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
      d.C x z * star ((d.C * d.Vc * d.C) x z)) = Q + star Q := by
    simp only [hQ, star_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    ring
  have hsplit : ∀ x z, ((f x - f z : ℝ) : ℂ) * (d.C * d.Vc * d.C) x z =
      (M * d.Vc * d.C) x z + (d.C * d.Vc * M) x z + (d.C * X * d.C) x z := fun x z => by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, hM, hX,
      of_apply]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [RespData.Vc, Matrix.add_apply, diagonal_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true, sub_self, Complex.ofReal_zero, zero_mul]
      push_cast
      ring
    · simp only [hkl, ite_false, zero_add]
      push_cast
      ring
  have hQs : Q = (∑ x, (∑ z, (M * d.Vc * d.C) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z))) +
      (∑ x, (∑ z, (d.C * d.Vc * M) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z))) +
      ∑ x, ∑ z, (d.C * X * d.C) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z) := by
    simp only [hQ, hsplit, add_mul, Finset.sum_add_distrib]
  have hstar : ∑ x, ∑ z, ‖star (((f x - f z : ℝ) : ℂ) * d.C x z)‖ ^ 2 ≤ 1 ^ 2 * Φ := by
    simp only [norm_star, one_pow, one_mul, hΦ, le_refl]
  have h1 : ‖∑ x, ∑ z, (M * d.Vc * d.C) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z)‖ ≤
      t * 1 * Φ := by
    refine loc_cs2 _ _ ht zero_le_one hΦ0 ?_ hstar
    have hP := loc_op_T (loc_op_mul hVc hop)
    rw [mul_one] at hP
    have := loc_hs_right hP M
    rw [hΦM, ← Matrix.mul_assoc] at this
    exact this
  have h2 : ‖∑ x, ∑ z, (d.C * d.Vc * M) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z)‖ ≤
      t * 1 * Φ := by
    refine loc_cs2 _ _ ht zero_le_one hΦ0 ?_ hstar
    have hP := loc_op_mul hop hVc
    rw [one_mul] at hP
    have := loc_hs_left hP M
    rw [hΦM] at this
    exact this
  have h3 := loc_T d hm hc hsym hop hrow hu f
  rw [hR]
  have hQb : ‖Q‖ ≤ (2 * t + s + 2 * Real.sqrt s) * Φ := by
    rw [hQs]
    refine (norm_add_le _ _).trans ?_
    have h4 := norm_add_le (∑ x, ∑ z, (M * d.Vc * d.C) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z))
      (∑ x, ∑ z, (d.C * d.Vc * M) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z))
    have e3 : ∑ x, ∑ z, (d.C * X * d.C) x z * star (((f x - f z : ℝ) : ℂ) * d.C x z) =
        ∑ x, ∑ z, (d.C * (of fun k l => ((f k - f l : ℝ) : ℂ) * d.B k l) * d.C) x z *
          star (((f x - f z : ℝ) : ℂ) * d.C x z) := rfl
    rw [e3]
    nlinarith
  calc ‖Q + star Q‖ ≤ ‖Q‖ + ‖star Q‖ := norm_add_le _ _
    _ = 2 * ‖Q‖ := by rw [norm_star]; ring
    _ ≤ _ := by linarith

/-! ### The cancellation in (13.11) -/

/-- The exact cancellation of (13.11): with `a` symmetric and row sums `K`,
`∑_{x,z}(f_x − f_z)²(−2a_xz + ∑ⱼa_xja_jz/Kⱼ) + 2∑ⱼ(∑_z a_jz(fⱼ − f_z))²/Kⱼ = 0`. -/
private theorem loc_cancel (a : Site l → Site l → ℝ) (K : Site l → ℝ) (hK : ∀ x, 0 < K x)
    (hsym : ∀ x z, a z x = a x z) (hrow : ∀ x, ∑ z, a x z = K x) (f : Site l → ℝ) :
    (∑ x, (∑ z, (f x - f z) ^ 2 * (-2 * a x z + ∑ j, a x j * a j z / K j))) +
      2 * ∑ j, (∑ z, a j z * (f j - f z)) ^ 2 / K j = 0 := by
  set S1 : Site l → ℝ := fun j => ∑ z, a j z * f z with hS1
  set S2 : Site l → ℝ := fun j => ∑ z, a j z * f z ^ 2 with hS2
  have hcol : ∀ z, ∑ x, a x z = K z := fun z => by
    rw [← hrow z]
    exact Finset.sum_congr rfl fun x _ => by rw [hsym]
  have i1 : ∀ j, ∑ z, a j z * (f j - f z) = K j * f j - S1 j := fun j => by
    simp only [hS1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow j]
  have i2 : ∑ x, ∑ z, (f x - f z) ^ 2 * a x z = 2 * (∑ x, K x * f x ^ 2) - 2 * ∑ x, f x * S1 x := by
    have e : ∀ x z, (f x - f z) ^ 2 * a x z =
        a x z * f x ^ 2 - 2 * (f x * (a x z * f z)) + a x z * f z ^ 2 := fun x z => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hrow, hS1]
    rw [Finset.sum_comm (f := fun x z => a x z * f z ^ 2)]
    simp only [← Finset.sum_mul, hcol]
    ring
  have i3 : ∀ j, ∑ x, ∑ z, (f x - f z) ^ 2 * (a j x * a j z) = 2 * K j * S2 j - 2 * S1 j ^ 2 :=
    fun j => by
      have e : ∀ x z, (f x - f z) ^ 2 * (a j x * a j z) = (a j x * f x ^ 2) * a j z -
          2 * ((a j x * f x) * (a j z * f z)) + a j x * (a j z * f z ^ 2) := fun x z => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hrow, hS1, hS2]
      ring
  have i4 : ∑ j, S2 j = ∑ x, K x * f x ^ 2 := by
    simp only [hS2]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol]
  have i5 : ∑ x, ∑ z, (f x - f z) ^ 2 * ∑ j, a x j * a j z / K j =
      ∑ j, (2 * K j * S2 j - 2 * S1 j ^ 2) / K j := by
    simp only [Finset.mul_sum]
    rw [loc_sum3 (fun j x z => (f x - f z) ^ 2 * (a x j * a j z / K j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← i3 j, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ => by rw [hsym j x]; ring
  have e : ∑ x, ∑ z, (f x - f z) ^ 2 * (-2 * a x z + ∑ j, a x j * a j z / K j) =
      -2 * (∑ x, (∑ z, (f x - f z) ^ 2 * a x z)) +
        ∑ x, ∑ z, (f x - f z) ^ 2 * ∑ j, a x j * a j z / K j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e, i2, i5]
  simp only [i1]
  have e2 : ∀ j, (2 * K j * S2 j - 2 * S1 j ^ 2) / K j + 2 * ((K j * f j - S1 j) ^ 2 / K j) =
      2 * S2 j + 2 * (K j * f j ^ 2) - 4 * (f j * S1 j) := fun j => by
    have := (hK j).ne'
    field_simp
    ring
  have e3 : (∑ j, (2 * K j * S2 j - 2 * S1 j ^ 2) / K j) + 2 * ∑ j, (K j * f j - S1 j) ^ 2 / K j =
      2 * (∑ j, S2 j) + 2 * (∑ j, K j * f j ^ 2) - 4 * ∑ j, f j * S1 j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => e2 j,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
  linarith [e3, i4]

omit [NeZero l] in
/-- The drift of `|C_xz|²` in terms of the drift and noise of `C_xz` of (13.2): the entrywise
identity behind (13.11). -/
private theorem loc_alg {ι : Type*} [Fintype ι] (c A : ℂ) (vx vz : ℝ) (w w' : ι → ℝ)
    (N N0 : ι → ℂ) :
    (-c + A + (((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) * c +
        (∑ i, (((w i + w' i : ℝ)) : ℂ) * N i) / 2) * star c +
      c * star (-c + A + (((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) * c +
        (∑ i, (((w i + w' i : ℝ)) : ℂ) * N i) / 2) +
      ∑ j, (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * c) *
        star (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * c) =
    ((-2 * ‖c‖ ^ 2 + ∑ j, ‖N0 j‖ ^ 2 : ℝ) : ℂ) + (A * star c + c * star A) +
      (((vx + vz) * ‖c‖ ^ 2 : ℝ) : ℂ) + (((∑ i, w i * w' i) * ‖c‖ ^ 2 : ℝ) : ℂ) +
      (∑ i, ((w i + w' i : ℝ) : ℂ) * (N i * star c + c * star (N i))) +
      ∑ j, (N j * star (N j) - N0 j * star (N0 j)) := by
  have hcc : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * star c := by
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    ring
  have hN0 : ((∑ j, ‖N0 j‖ ^ 2 : ℝ) : ℂ) = ∑ j, N0 j * star (N0 j) := by
    push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, Complex.mul_conj']
  have F1 : ∑ j, (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * c) *
      star (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * c) =
      (∑ j, N j * star (N j)) + (1 / 2) * ((∑ i, (((w i + w' i : ℝ)) : ℂ) * N i) * star c +
        c * ∑ i, (((w i + w' i : ℝ)) : ℂ) * star (N i)) +
        (1 / 4) * (∑ j, (((w j + w' j) ^ 2 : ℝ) : ℂ)) * (c * star c) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have F2 : (∑ j, (((w j + w' j) ^ 2 : ℝ) : ℂ)) - ((∑ i, (w i - w' i) ^ 2 : ℝ) : ℂ) =
      4 * ((∑ i, w i * w' i : ℝ) : ℂ) := by
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have F3 : star (∑ i, (((w i + w' i : ℝ)) : ℂ) * N i) =
      ∑ i, (((w i + w' i : ℝ)) : ℂ) * star (N i) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [star_mul', show star (((w i + w' i : ℝ)) : ℂ) = (((w i + w' i : ℝ)) : ℂ) by
        rw [Complex.star_def, Complex.conj_ofReal]]
  have F4 : ∑ i, ((w i + w' i : ℝ) : ℂ) * (N i * star c + c * star (N i)) =
      (∑ i, (((w i + w' i : ℝ)) : ℂ) * N i) * star c +
        c * ∑ i, (((w i + w' i : ℝ)) : ℂ) * star (N i) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have F5 : ∑ j, (N j * star (N j) - N0 j * star (N0 j)) =
      (∑ j, N j * star (N j)) - ∑ j, N0 j * star (N0 j) := Finset.sum_sub_distrib _ _
  have hst : star ((((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ)) =
      (((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [F1, F4, F5]
  simp only [star_add, star_neg, star_mul', star_div₀, F3, hst]
  rw [show star (2 : ℂ) = 2 from by simp]
  have F2' := F2
  rw [show (((-2 * ‖c‖ ^ 2 + ∑ j, ‖N0 j‖ ^ 2 : ℝ)) : ℂ) =
    -2 * ((‖c‖ ^ 2 : ℝ) : ℂ) + ((∑ j, ‖N0 j‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, hN0,
    show ((((vx + vz) * ‖c‖ ^ 2 : ℝ)) : ℂ) = ((vx + vz : ℝ) : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring,
    show ((((∑ i, w i * w' i) * ‖c‖ ^ 2 : ℝ)) : ℂ) =
      ((∑ i, w i * w' i : ℝ) : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, hcc]
  rw [show ((((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ)) : ℂ) =
    ((vx + vz : ℝ) : ℂ) / 2 - ((∑ i, (w i - w' i) ^ 2 : ℝ) : ℂ) / 8 by push_cast; ring]
  linear_combination (1 / 4 : ℂ) * (c * star c) * F2'

/-- `|N⁰(j)_xz|² = |C_xj|²|C_jz|²/(𝔪cⱼ)`. -/
private theorem loc_N0norm (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (j x z : Site l) :
    ‖d.N0 j x z‖ ^ 2 = ‖d.C x j‖ ^ 2 * ‖d.C j z‖ ^ 2 / (d.m * d.mass j) := by
  simp only [RespData.N0, Matrix.neg_apply, loc_mdm, RespData.Zdir, mul_ite, ite_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, norm_neg, norm_mul, mul_pow,
    Complex.norm_real]
  rw [Real.norm_of_nonneg (by positivity), div_pow, one_pow,
    Real.sq_sqrt (mul_pos hm (hc j)).le]
  ring

/-- The drift of `T⁰_xz` at a state of `BranchState`, split as in (13.11):
`𝔪 dT⁰_xz = −2|C_xz|² + ∑ⱼ|N⁰(j)_xz|² + (remainder)`. -/
private theorem loc_genT {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) (x z : Site l) :
    gen γ (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) p =
      (((branchCl E γ Y ν p).m⁻¹ : ℝ) : ℂ) *
        (((-2 * ‖(branchCl E γ Y ν p).C x z‖ ^ 2 +
            ∑ j, ‖(branchCl E γ Y ν p).N0 j x z‖ ^ 2 : ℝ) : ℂ) +
          (((branchCl E γ Y ν p).C * (branchCl E γ Y ν p).Vc * (branchCl E γ Y ν p).C) x z *
              star ((branchCl E γ Y ν p).C x z) + (branchCl E γ Y ν p).C x z *
              star (((branchCl E γ Y ν p).C * (branchCl E γ Y ν p).Vc *
                (branchCl E γ Y ν p).C) x z)) +
          (((((branchCl E γ Y ν p).v x).im + ((branchCl E γ Y ν p).v z).im) *
            ‖(branchCl E γ Y ν p).C x z‖ ^ 2 : ℝ) : ℂ) +
          (((∑ i, ((branchCl E γ Y ν p).u i x).im * ((branchCl E γ Y ν p).u i z).im) *
            ‖(branchCl E γ Y ν p).C x z‖ ^ 2 : ℝ) : ℂ) +
          (∑ i, (((((branchCl E γ Y ν p).u i x).im + ((branchCl E γ Y ν p).u i z).im) : ℝ) : ℂ) *
            ((branchCl E γ Y ν p).Nxi i x z * star ((branchCl E γ Y ν p).C x z) +
              (branchCl E γ Y ν p).C x z * star ((branchCl E γ Y ν p).Nxi i x z))) +
          ∑ j, ((branchCl E γ Y ν p).Nxi j x z * star ((branchCl E γ Y ν p).Nxi j x z) -
            (branchCl E γ Y ν p).N0 j x z * star ((branchCl E γ Y ν p).N0 j x z))) := by
  have ⟨hγ, hY, _, hν, hp, _⟩ := hst
  have hn : ∀ j, noiseCoef γ (fun p' => (branchCl E γ Y ν p').C x z) p j = _ :=
    fun j => (loc_resp hst j x z).2.2.2.2.1
  rw [(loc_T0 hγ hY hν hp x z).2.2, loc_minv, (loc_resp hst x x z).2.2.2.2.2]
  simp only [hn]
  set d := branchCl E γ Y ν p
  have h := loc_alg (d.C x z) ((d.C * d.Vc * d.C) x z) (d.v x).im (d.v z).im
    (fun i => (d.u i x).im) (fun i => (d.u i z).im) (fun i => d.Nxi i x z) (fun j => d.N0 j x z)
  beta_reduce at h
  rw [h]

/-- The forms equation (13.11) for a matrix `𝓜` of Laplacian shape whose entries `G` have the
split of (13.11): `|f*(𝓜 + 𝓛Γ⁻¹𝓛)f| ≤ K(‖v‖_∞ + √ε + ε) f*𝓛f`. -/
private theorem loc_forms_core (d : RespData l) {C₀ CW : ℝ} (hC₀ : 0 ≤ C₀) (hCW : 0 < CW)
    (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (hdet : IsUnit (1 - d.Qd).det) (hS : L2cLe d.mass d.S C₀)
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ CW * (d.J 0 / d.m))
    (hB : OpNormLe d.B (CW * Real.sqrt (d.J 0 / d.m))) (hε : 0 ≤ d.J 0 / d.m)
    (G : Site l → Site l → ℂ) (hGs : ∀ x z, G z x = G x z)
    (hG : ∀ x z, G x z = ((d.m⁻¹ : ℝ) : ℂ) *
      (((-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.N0 j x z‖ ^ 2 : ℝ) : ℂ) +
        ((d.C * d.Vc * d.C) x z * star (d.C x z) + d.C x z * star ((d.C * d.Vc * d.C) x z)) +
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
        (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
        (∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
          (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z))) +
        ∑ j, (d.Nxi j x z * star (d.Nxi j x z) - d.N0 j x z * star (d.N0 j x z))))
    (Mg Lc : Matrix (Site l) (Site l) ℂ)
    (hMg : ∀ x b, Mg x b = (if x = b then ∑ z, G x z else 0) - G x b)
    (hLc : ∀ x b, Lc x b = ((d.Lap x b : ℝ) : ℂ)) (f : Site l → ℝ) :
    ‖(fun i => (f i : ℂ)) ⬝ᵥ ((Mg + Lc * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) * Lc) *ᵥ
        fun i => (f i : ℂ))‖ ≤
      (10 + 15 * CW + (12 + 8 * C₀) * Real.sqrt CW) *
        (supNorm d.v + Real.sqrt (d.J 0 / d.m) + d.J 0 / d.m) * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  set Ex : Site l → Site l → ℂ := fun x z => ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)) +
      ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
      (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
      (∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
        (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z))) +
      ∑ j, (d.Nxi j x z * star (d.Nxi j x z) - d.N0 j x z * star (d.N0 j x z)) with hEx'
  have hEx : ∀ x z, Ex x z = ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)) +
      ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
      (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ) +
      (∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
        (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z))) +
      ∑ j, (d.Nxi j x z * star (d.Nxi j x z) - d.N0 j x z * star (d.N0 j x z)) :=
    fun x z => rfl
  have hG' : ∀ x z, G x z = ((d.m⁻¹ : ℝ) : ℂ) *
      (((-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.N0 j x z‖ ^ 2 : ℝ) : ℂ) + Ex x z) := fun x z => by
    rw [hG, hEx]
    ring
  set ε := d.J 0 / d.m with hεd
  set s := CW * ε with hsd
  have hs : 0 ≤ s := mul_nonneg hCW.le hε
  set Φ := ∑ x, ∑ z, ‖((f x - f z : ℝ) : ℂ) * d.C x z‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT0 : ∀ x, ∑ z, d.T0 x z = d.mass x := fun x => by
    simp only [RespData.T0, ← Finset.sum_div, hrow x]
    have := hm.ne'
    field_simp
  have hT0s : ∀ x z, d.T0 z x = d.T0 x z := fun x z => by simp only [RespData.T0, hsym]
  have hLr : ∀ x b, d.Lap x b = (if x = b then ∑ z, d.T0 x z else 0) - d.T0 x b := fun x b => by
    simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, hT0]
  have hLc' : ∀ x b, Lc x b =
      (if x = b then ∑ z, ((d.T0 x z : ℝ) : ℂ) else 0) - ((d.T0 x b : ℝ) : ℂ) := fun x b => by
    rw [hLc, hLr]
    split_ifs <;> push_cast <;> ring
  -- the three forms
  have h1 : (fun i => (f i : ℂ)) ⬝ᵥ (Mg *ᵥ fun i => (f i : ℂ)) =
      (1 / 2 : ℂ) * ∑ x, ∑ z, G x z * ((f x : ℂ) - f z) * ((f x : ℂ) - f z) :=
    loc_lapform _ _ hMg hGs _ _
  set g : Site l → ℝ := fun b => ∑ z, d.T0 b z * (f b - f z) with hg
  have hLf : (Lc *ᵥ fun i => (f i : ℂ)) = fun b => ((g b : ℝ) : ℂ) := by
    funext b
    rw [loc_lapvec _ _ hLc', hg]
    push_cast
    rfl
  have hLsym : Lcᵀ = Lc := by
    ext x b
    rw [transpose_apply, hLc', hLc']
    by_cases h : x = b
    · subst h; rfl
    · simp only [h, Ne.symm h, ite_false, hT0s]
  have h2 : (fun i => (f i : ℂ)) ⬝ᵥ ((Lc * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) * Lc) *ᵥ
      fun i => (f i : ℂ)) = ((∑ b, g b ^ 2 / d.mass b : ℝ) : ℂ) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hLsym, hLf]
    simp only [dotProduct, mulVec_diagonal]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h3 : f ⬝ᵥ (d.Lap *ᵥ f) = d.m⁻¹ / 2 * Φ := by
    rw [loc_lapform _ _ hLr hT0s, hΦ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [loc_Mnorm, RespData.T0]
    ring
  -- the cancellation
  have hcan : (1 / 2 : ℝ) * (∑ x, (∑ z, d.m⁻¹ *
      ((-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.N0 j x z‖ ^ 2) * (f x - f z) ^ 2))) +
      ∑ b, g b ^ 2 / d.mass b = 0 := by
    have h := loc_cancel (fun x z => ‖d.C x z‖ ^ 2) (fun x => d.m * d.mass x)
      (fun x => mul_pos hm (hc x)) (fun x z => by simp only [hsym]) hrow f
    have e1 : ∑ x, ∑ z, d.m⁻¹ * ((-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.N0 j x z‖ ^ 2) * (f x - f z) ^ 2) =
        d.m⁻¹ * ∑ x, ∑ z, (f x - f z) ^ 2 *
          (-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.C x j‖ ^ 2 * ‖d.C j z‖ ^ 2 / (d.m * d.mass j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [loc_N0norm d hm hc]
      ring
    have e2 : ∑ b, g b ^ 2 / d.mass b =
        d.m⁻¹ * ∑ j, (∑ z, ‖d.C j z‖ ^ 2 * (f j - f z)) ^ 2 / (d.m * d.mass j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have eg : g j = d.m⁻¹ * ∑ z, ‖d.C j z‖ ^ 2 * (f j - f z) := by
        simp only [hg, RespData.T0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [eg]
      have := (hc j).ne'
      have := hm.ne'
      field_simp
    rw [e1, e2]
    linear_combination (d.m⁻¹ / 2) * h
  -- the split
  set R := ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * Ex x z with hR
  have hsplit : (fun i => (f i : ℂ)) ⬝ᵥ ((Mg + Lc * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) *
      Lc) *ᵥ fun i => (f i : ℂ)) = ((d.m⁻¹ / 2 : ℝ) : ℂ) * R := by
    rw [add_mulVec, dotProduct_add, h1, h2]
    have eG : ∀ x z, G x z * ((f x : ℂ) - f z) * ((f x : ℂ) - f z) =
        ((d.m⁻¹ * ((-2 * ‖d.C x z‖ ^ 2 + ∑ j, ‖d.N0 j x z‖ ^ 2) * (f x - f z) ^ 2) : ℝ) : ℂ) +
          ((d.m⁻¹ : ℝ) : ℂ) * ((((f x - f z) ^ 2 : ℝ) : ℂ) * Ex x z) := fun x z => by
      rw [hG']
      push_cast
      ring
    simp only [eG, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc' := congrArg (fun r : ℝ => (r : ℂ)) hcan
    push_cast at hc'
    rw [hR]
    push_cast
    linear_combination hc'
  -- the bounds
  have hu' : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ s := hu
  have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
  have hsq : 0 ≤ CW * Real.sqrt ε := mul_nonneg hCW.le (Real.sqrt_nonneg _)
  have hVc : OpNormLe d.Vc (2 * (supNorm d.v + CW * Real.sqrt ε)) :=
    loc_op_add hsv hsq (loc_op_diag d.v) hB
  have r1 := loc_R1 d hm hc hsym hop hrow hu' (by positivity) hVc f
  have r2 := loc_R2 d f
  have r3 := loc_R3 d f hu'
  have r4 := loc_R4 d hC₀ hm hc hsym hrow hS hu' f
  have r5 := loc_R5 d hm hc hsym hop hrow hdet hu' f
  have hRs : R = (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((d.C * d.Vc * d.C) x z * star (d.C x z) + d.C x z * star ((d.C * d.Vc * d.C) x z)))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * (∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
        (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z))))) +
      ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ j, (d.Nxi j x z * star (d.Nxi j x z) -
        d.N0 j x z * star (d.N0 j x z)) := by
    simp only [hR, hEx, mul_add, Finset.sum_add_distrib]
  have hsqs : Real.sqrt s = Real.sqrt CW * Real.sqrt ε := Real.sqrt_mul hCW.le ε
  have hRb : ‖R‖ ≤ (10 + 15 * CW + (12 + 8 * C₀) * Real.sqrt CW) *
      (supNorm d.v + Real.sqrt ε + ε) * Φ := by
    rw [hRs]
    have t1 := norm_add_le
      ((∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))) +
      ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
        (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z)))
      (∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ j, (d.Nxi j x z * star (d.Nxi j x z) -
        d.N0 j x z * star (d.N0 j x z)))
    have t2 := norm_add_le
      ((∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)))) +
      (∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))) +
      ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))
      (∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ∑ i, ((((d.u i x).im + (d.u i z).im) : ℝ) : ℂ) *
        (d.Nxi i x z * star (d.C x z) + d.C x z * star (d.Nxi i x z)))
    have t3 := norm_add_le
      ((∑ x, (∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)))) +
      ∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))
      (∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        (((∑ i, (d.u i x).im * (d.u i z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))
    have t4 := norm_add_le
      (∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) * ((d.C * d.Vc * d.C) x z * star (d.C x z) +
        d.C x z * star ((d.C * d.Vc * d.C) x z)))
      (∑ x, ∑ z, (((f x - f z) ^ 2 : ℝ) : ℂ) *
        ((((d.v x).im + (d.v z).im) * ‖d.C x z‖ ^ 2 : ℝ) : ℂ))
    have hbound : 2 * (2 * (2 * (supNorm d.v + CW * Real.sqrt ε)) + s + 2 * Real.sqrt s) +
        2 * supNorm d.v + s + 8 * C₀ * Real.sqrt s + (8 * Real.sqrt s + 4 * s) ≤
        (10 + 15 * CW + (12 + 8 * C₀) * Real.sqrt CW) * (supNorm d.v + Real.sqrt ε + ε) := by
      rw [hsqs, hsd]
      have a1 := Real.sqrt_nonneg CW
      have a2 := Real.sqrt_nonneg ε
      have a3 : 0 ≤ C₀ * Real.sqrt CW * Real.sqrt ε := by positivity
      have a4 : 0 ≤ CW * supNorm d.v := mul_nonneg hCW.le hsv
      have a5 : 0 ≤ Real.sqrt CW * supNorm d.v := mul_nonneg a1 hsv
      have a6 : 0 ≤ C₀ * Real.sqrt CW * supNorm d.v := by positivity
      have a7 : 0 ≤ CW * Real.sqrt ε := mul_nonneg hCW.le a2
      have a8 : 0 ≤ Real.sqrt CW * ε := mul_nonneg a1 hε
      have a9 : 0 ≤ C₀ * Real.sqrt CW * ε := by positivity
      have a10 : 0 ≤ Real.sqrt CW * Real.sqrt ε := mul_nonneg a1 a2
      nlinarith
    calc _ ≤ 2 * (2 * (2 * (supNorm d.v + CW * Real.sqrt ε)) + s + 2 * Real.sqrt s) * Φ +
          2 * supNorm d.v * Φ + s * Φ + 8 * C₀ * Real.sqrt s * Φ +
          (8 * Real.sqrt s + 4 * s) * Φ := by linarith [t1, t2, t3, t4, r1, r2, r3, r4, r5]
      _ = (2 * (2 * (2 * (supNorm d.v + CW * Real.sqrt ε)) + s + 2 * Real.sqrt s) +
          2 * supNorm d.v + s + 8 * C₀ * Real.sqrt s + (8 * Real.sqrt s + 4 * s)) * Φ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound hΦ0
  rw [hsplit, h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hm2 : 0 ≤ d.m⁻¹ / 2 := by positivity
  calc d.m⁻¹ / 2 * ‖R‖ ≤ d.m⁻¹ / 2 * ((10 + 15 * CW + (12 + 8 * C₀) * Real.sqrt CW) *
        (supNorm d.v + Real.sqrt ε + ε) * Φ) := mul_le_mul_of_nonneg_left hRb hm2
    _ = _ := by ring

/-- (13.11) at a branch without gap: `d𝓛 = −𝓛Γ⁻¹𝓛 ds + d𝒩 + 𝓡 ds` with
`|f*𝓡f| ≲ (‖v‖_∞ + √ε + ε) f*𝓛f` for real `f`. -/
theorem cl_forms (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState E γ Y a C₀ 𝔟 ν U p →
    let d := branchCl E γ Y ν p
    let ε := d.J 0 / d.m
    let Lc := branchLap E γ Y ν p
    ∀ f : Site l → ℝ,
      ‖(fun i => (f i : ℂ)) ⬝ᵥ ((genM γ (branchLap E γ Y ν) p +
          Lc * diagonal (fun x => (((d.mass x)⁻¹ : ℝ) : ℂ)) * Lc) *ᵥ fun i => (f i : ℂ))‖ ≤
        C * (supNorm d.v + Real.sqrt ε + ε) * (f ⬝ᵥ (d.Lap *ᵥ f)) := by
  obtain ⟨CW, hCW, hF⟩ := loc_facts C₀ a hC₀ ha
  refine ⟨10 + 15 * CW + (12 + 8 * C₀) * Real.sqrt CW, by positivity, ?_⟩
  intro l _ E γ Y 𝔟 ν U p hst d ε Lc f
  obtain ⟨hm, hc, hsym, hop, -, hrow, hdet, hS, hu, hB, -, -, hε⟩ := hF l E γ Y 𝔟 ν U p hst
  have ⟨hγ, hY, _, hν, hp, _⟩ := hst
  have L := loc_lapM hγ hY hν hp
  exact loc_forms_core d (by linarith) hCW hm hc hsym hop hrow hdet hS hu hB hε
    (fun x z => gen γ (fun p' => (((branchCl E γ Y ν p').T0 x z : ℝ) : ℂ)) p)
    (fun x z => L.2.2.2 x z) (fun x z => loc_genT hst x z) (genM γ (branchLap E γ Y ν) p) Lc
    L.2.1 (fun x b => rfl) f

/-! ### The analytic matrices (13.12) -/

omit [NeZero l] in
/-- The noise and drift of `X = WP⁻¹` with `W = CσC`, `P = βy_ay_b` from those of `C`, `y`, `β`
of (13.2): `dX(j) = (N(j)σC + CσN(j))/P` and `𝓛X = −X + (𝒜σC + Cσ𝒜 + ∑ⱼN(j)σN(j))/P`. -/
private theorem loc_alg2 {ι : Type*} [Fintype ι] (σ : ℂ →+* ℂ) (hreal : ∀ r : ℝ, σ r = r)
    (C A X P gX : ℂ) (hP : P ≠ 0) (va vb : ℝ) (w w' : ι → ℝ) (N nX : ι → ℂ)
    (hXP : X * P = C * σ C)
    (hn : ∀ j, nX j * P + X * (P * ((w j + w' j : ℝ) : ℂ)) =
      (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C) * σ C +
        C * σ (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C))
    (hg : gX * P + X * (P * ((-1 + va + vb + ∑ i, w i * w' i : ℝ) : ℂ)) +
        ∑ j, nX j * (P * ((w j + w' j : ℝ) : ℂ)) =
      (-C + A + (((va + vb) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) * C +
          (∑ i, ((w i + w' i : ℝ) : ℂ) * N i) / 2) * σ C +
        C * σ (-C + A + (((va + vb) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) * C +
          (∑ i, ((w i + w' i : ℝ) : ℂ) * N i) / 2) +
        ∑ j, (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C) *
          σ (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C)) :
    (∀ j, nX j = (N j * σ C + C * σ (N j)) / P) ∧
      gX = -X + ((A * σ C + C * σ A) + ∑ j, N j * σ (N j)) / P := by
  have hn' : ∀ j, nX j * P = N j * σ C + C * σ (N j) := fun j => by
    have h := hn j
    simp only [map_add, map_mul, hreal] at h
    push_cast at h
    linear_combination h - ((w j : ℂ) + w' j) * hXP
  refine ⟨fun j => by rw [eq_div_iff hP, hn' j], ?_⟩
  rw [eq_comm, neg_add_eq_sub, sub_eq_iff_eq_add, div_eq_iff hP]
  have F1 : ∑ j, (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C) *
      σ (N j + (((w j + w' j) / 2 : ℝ) : ℂ) * C) =
      (∑ j, N j * σ (N j)) + (1 / 2) * ((∑ i, ((w i + w' i : ℝ) : ℂ) * N i) * σ C +
        C * ∑ i, ((w i + w' i : ℝ) : ℂ) * σ (N i)) +
        (1 / 4) * (∑ j, (((w j + w' j) ^ 2 : ℝ) : ℂ)) * (C * σ C) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, map_mul, hreal]
    push_cast
    ring
  have F2 : (∑ j, (((w j + w' j) ^ 2 : ℝ) : ℂ)) - ((∑ i, (w i - w' i) ^ 2 : ℝ) : ℂ) =
      4 * ((∑ i, w i * w' i : ℝ) : ℂ) := by
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have F3 : σ (∑ i, ((w i + w' i : ℝ) : ℂ) * N i) = ∑ i, ((w i + w' i : ℝ) : ℂ) * σ (N i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hreal]
  have F4 : ∑ j, nX j * (P * ((w j + w' j : ℝ) : ℂ)) =
      (∑ i, ((w i + w' i : ℝ) : ℂ) * N i) * σ C + C * ∑ i, ((w i + w' i : ℝ) : ℂ) * σ (N i) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show nX j * (P * ((w j + w' j : ℝ) : ℂ)) = (nX j * P) * ((w j + w' j : ℝ) : ℂ) by ring,
      hn' j]
    ring
  rw [F1, F4] at hg
  have hs : σ ((((va + vb) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ)) =
      (((va + vb) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ) : ℂ) := hreal _
  simp only [map_add, map_neg, map_mul, map_div₀, hs, F3, map_ofNat] at hg
  rw [show ((((va + vb) / 2 - (∑ i, (w i - w' i) ^ 2) / 8 : ℝ)) : ℂ) =
    ((va + vb : ℝ) : ℂ) / 2 - ((∑ i, (w i - w' i) ^ 2 : ℝ) : ℂ) / 8 by push_cast; ring] at hg
  rw [show (((-1 + va + vb + ∑ i, w i * w' i : ℝ)) : ℂ) =
    -1 + ((va + vb : ℝ) : ℂ) + ((∑ i, w i * w' i : ℝ) : ℂ) by push_cast; ring] at hg
  linear_combination -hg - (1 / 4 : ℂ) * (C * σ C) * F2 +
    (((va + vb : ℝ) : ℂ) + ((∑ i, w i * w' i : ℝ) : ℂ) - 2) * hXP

/-- The noise and drift of `P_ab = βy_ay_b` at a state of `BranchState`:
`dP(j) = P(w_{ja} + w_{jb})` and `𝓛P = P(−1 + Im v_a + Im v_b + ∑ⱼw_{ja}w_{jb})`. -/
private theorem loc_Pcalc {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      (((branchCl E γ Y ν p').y x : ℝ) : ℂ) * (((branchCl E γ Y ν p').y z : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      (((branchCl E γ Y ν p').y x : ℝ) : ℂ) * (((branchCl E γ Y ν p').y z : ℝ) : ℂ)) p j =
      (((branchCl E γ Y ν p).β : ℝ) : ℂ) * (((branchCl E γ Y ν p).y x : ℝ) : ℂ) *
        (((branchCl E γ Y ν p).y z : ℝ) : ℂ) *
        ((((branchCl E γ Y ν p).u j x).im + ((branchCl E γ Y ν p).u j z).im : ℝ) : ℂ)) ∧
    gen γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      (((branchCl E γ Y ν p').y x : ℝ) : ℂ) * (((branchCl E γ Y ν p').y z : ℝ) : ℂ)) p =
      (((branchCl E γ Y ν p).β : ℝ) : ℂ) * (((branchCl E γ Y ν p).y x : ℝ) : ℂ) *
        (((branchCl E γ Y ν p).y z : ℝ) : ℂ) *
        ((-1 + ((branchCl E γ Y ν p).v x).im + ((branchCl E γ Y ν p).v z).im +
          ∑ i, ((branchCl E γ Y ν p).u i x).im * ((branchCl E γ Y ν p).u i z).im : ℝ) : ℂ) := by
  have ⟨hγ, hY, _, hν, hp, _⟩ := hst
  have S := loc_smooth hγ hY hν hp
  have h1 := gen_prod_rule hγ S.2.2.2 (S.2.2.1 x)
  have h1s : ContDiffAt ℝ 2 (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      (((branchCl E γ Y ν p').y x : ℝ) : ℂ)) p := S.2.2.2.mul (S.2.2.1 x)
  have h2 := gen_prod_rule hγ h1s (S.2.2.1 z)
  have R := fun j => loc_resp hst j x z
  have Rz := fun j => loc_resp hst j z x
  refine ⟨h1s.mul (S.2.2.1 z), fun j => ?_, ?_⟩
  · rw [h2.1 j, h1.1 j, (R j).2.2.1, (R j).1, (Rz j).1]
    push_cast
    ring
  · have hb : ∀ j, noiseCoef γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) p j = 0 :=
      fun j => (R j).2.2.1
    have hn1 : ∀ j, noiseCoef γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
        (((branchCl E γ Y ν p').y x : ℝ) : ℂ)) p j =
        (((branchCl E γ Y ν p).β : ℝ) : ℂ) * ((((branchCl E γ Y ν p).y x *
          ((branchCl E γ Y ν p).u j x).im : ℝ)) : ℂ) := fun j => by
      rw [h1.1 j, hb, (R j).1]
      ring
    have hyz : ∀ j, noiseCoef γ (fun p' => (((branchCl E γ Y ν p').y z : ℝ) : ℂ)) p j =
        ((((branchCl E γ Y ν p).y z * ((branchCl E γ Y ν p).u j z).im : ℝ)) : ℂ) :=
      fun j => (Rz j).1
    rw [h2.2, h1.2, (R x).2.2.2.1, (R x).2.1, (Rz x).2.1]
    simp only [hb, hn1, hyz, zero_mul, Finset.sum_const_zero, add_zero]
    have e : ∑ j, (((branchCl E γ Y ν p).β : ℝ) : ℂ) * ((((branchCl E γ Y ν p).y x *
        ((branchCl E γ Y ν p).u j x).im : ℝ)) : ℂ) * ((((branchCl E γ Y ν p).y z *
        ((branchCl E γ Y ν p).u j z).im : ℝ)) : ℂ) =
        (((branchCl E γ Y ν p).β : ℝ) : ℂ) * (((branchCl E γ Y ν p).y x : ℝ) : ℂ) *
        (((branchCl E γ Y ν p).y z : ℝ) : ℂ) * ((∑ i, ((branchCl E γ Y ν p).u i x).im *
          ((branchCl E γ Y ν p).u i z).im : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    push_cast
    ring

/-- The noise and drift of `X_xz = βG_xzσ(G_xz)` (`σ = id` gives `Q`, `σ = conj` gives `𝒫^♮`) at a
state of `BranchState`, from `XP = CσC` with `P = βy_xy_z`. -/
private theorem loc_Xcalc {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) (σL : ℂ →L[ℝ] ℂ) (σ : ℂ →+* ℂ)
    (hσ : ∀ w, σL w = σ w) (hreal : ∀ r : ℝ, σ r = r) (x z : Site l) :
    (((branchCl E γ Y ν p).β : ℝ) : ℂ) * (branchCl E γ Y ν p).G x z *
        σL ((branchCl E γ Y ν p).G x z) *
      ((((branchCl E γ Y ν p).β : ℝ) : ℂ) * (((branchCl E γ Y ν p).y x : ℝ) : ℂ) *
        (((branchCl E γ Y ν p).y z : ℝ) : ℂ)) =
      (branchCl E γ Y ν p).C x z * σ ((branchCl E γ Y ν p).C x z) ∧
    (∀ j, noiseCoef γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      (branchCl E γ Y ν p').G x z * σL ((branchCl E γ Y ν p').G x z)) p j =
      ((branchCl E γ Y ν p).Nxi j x z * σ ((branchCl E γ Y ν p).C x z) +
        (branchCl E γ Y ν p).C x z * σ ((branchCl E γ Y ν p).Nxi j x z)) /
      ((((branchCl E γ Y ν p).β : ℝ) : ℂ) * (((branchCl E γ Y ν p).y x : ℝ) : ℂ) *
        (((branchCl E γ Y ν p).y z : ℝ) : ℂ))) ∧
    gen γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      (branchCl E γ Y ν p').G x z * σL ((branchCl E γ Y ν p').G x z)) p =
      -((((branchCl E γ Y ν p).β : ℝ) : ℂ) * (branchCl E γ Y ν p).G x z *
        σL ((branchCl E γ Y ν p).G x z)) +
      ((((branchCl E γ Y ν p).C * (branchCl E γ Y ν p).Vc * (branchCl E γ Y ν p).C) x z *
          σ ((branchCl E γ Y ν p).C x z) + (branchCl E γ Y ν p).C x z *
          σ (((branchCl E γ Y ν p).C * (branchCl E γ Y ν p).Vc * (branchCl E γ Y ν p).C) x z)) +
        ∑ j, (branchCl E γ Y ν p).Nxi j x z * σ ((branchCl E γ Y ν p).Nxi j x z)) /
      ((((branchCl E γ Y ν p).β : ℝ) : ℂ) * (((branchCl E γ Y ν p).y x : ℝ) : ℂ) *
        (((branchCl E γ Y ν p).y z : ℝ) : ℂ)) := by
  have ⟨hγ, hY, _, hν, hp, _⟩ := hst
  have S := loc_smooth hγ hY hν hp
  have hXs : ContDiffAt ℝ 2 (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      (branchCl E γ Y ν p').G x z * σL ((branchCl E γ Y ν p').G x z)) p :=
    (S.2.2.2.mul (S.2.1 x z)).mul (σL.contDiff.contDiffAt.comp p (S.2.1 x z))
  have hP := loc_Pcalc hst x z
  have hid : ∀ p' ∈ U, (((branchCl E γ Y ν p').β : ℝ) : ℂ) * (branchCl E γ Y ν p').G x z *
      σL ((branchCl E γ Y ν p').G x z) * ((((branchCl E γ Y ν p').β : ℝ) : ℂ) *
        (((branchCl E γ Y ν p').y x : ℝ) : ℂ) * (((branchCl E γ Y ν p').y z : ℝ) : ℂ)) =
      (branchCl E γ Y ν p').C x z * σL ((branchCl E γ Y ν p').C x z) := fun p' hp' => by
    have hy := (loc_wardU hγ hY hν hp').2.2
    have sx : ((Real.sqrt ((branchCl E γ Y ν p').y x) : ℝ) : ℂ) *
        ((Real.sqrt ((branchCl E γ Y ν p').y x) : ℝ) : ℂ) =
        (((branchCl E γ Y ν p').y x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have sz : ((Real.sqrt ((branchCl E γ Y ν p').y z) : ℝ) : ℂ) *
        ((Real.sqrt ((branchCl E γ Y ν p').y z) : ℝ) : ℂ) =
        (((branchCl E γ Y ν p').y z : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy z).le]
    simp only [RespData.C, of_apply, hσ, map_mul, hreal]
    linear_combination (((branchCl E γ Y ν p').β : ℝ) : ℂ) ^ 2 * (branchCl E γ Y ν p').G x z *
      σ ((branchCl E γ Y ν p').G x z) * ((((branchCl E γ Y ν p').y z : ℝ) : ℂ) * (-sx) +
        ((Real.sqrt ((branchCl E γ Y ν p').y x) : ℝ) : ℂ) *
        ((Real.sqrt ((branchCl E γ Y ν p').y x) : ℝ) : ℂ) * (-sz))
  have hU : ∀ᶠ p' in 𝓝 p, p' ∈ U := hν.1.mem_nhds hp
  have hev : (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) * (branchCl E γ Y ν p').G x z *
      σL ((branchCl E γ Y ν p').G x z) * ((((branchCl E γ Y ν p').β : ℝ) : ℂ) *
        (((branchCl E γ Y ν p').y x : ℝ) : ℂ) * (((branchCl E γ Y ν p').y z : ℝ) : ℂ))) =ᶠ[𝓝 p]
      fun p' => (branchCl E γ Y ν p').C x z * σL ((branchCl E γ Y ν p').C x z) :=
    hU.mono hid
  have PR := gen_prod_rule hγ hXs hP.1
  have PW := loc_prod_clm hγ σL ((S.1) x z)
  have hy0 := (loc_wardU hγ hY hν hp).2.2
  have hβ0 : 0 < (branchCl E γ Y ν p).β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hP0 : (((branchCl E γ Y ν p).β : ℝ) : ℂ) * (((branchCl E γ Y ν p).y x : ℝ) : ℂ) *
      (((branchCl E γ Y ν p).y z : ℝ) : ℂ) ≠ 0 := by
    have := hy0 x
    have := hy0 z
    simp only [ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
    exact ⟨⟨hβ0.ne', (hy0 x).ne'⟩, (hy0 z).ne'⟩
  have hXP := hid p hp
  rw [hσ ((branchCl E γ Y ν p).C x z)] at hXP
  have hnC : ∀ j, noiseCoef γ (fun p' => (branchCl E γ Y ν p').C x z) p j = _ :=
    fun j => (loc_resp hst j x z).2.2.2.2.1
  have K := loc_alg2 σ hreal ((branchCl E γ Y ν p).C x z)
    (((branchCl E γ Y ν p).C * (branchCl E γ Y ν p).Vc * (branchCl E γ Y ν p).C) x z)
    ((((branchCl E γ Y ν p).β : ℝ) : ℂ) * (branchCl E γ Y ν p).G x z *
      σL ((branchCl E γ Y ν p).G x z))
    ((((branchCl E γ Y ν p).β : ℝ) : ℂ) * (((branchCl E γ Y ν p).y x : ℝ) : ℂ) *
      (((branchCl E γ Y ν p).y z : ℝ) : ℂ))
    (gen γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      (branchCl E γ Y ν p').G x z * σL ((branchCl E γ Y ν p').G x z)) p) hP0
    ((branchCl E γ Y ν p).v x).im ((branchCl E γ Y ν p).v z).im
    (fun i => ((branchCl E γ Y ν p).u i x).im) (fun i => ((branchCl E γ Y ν p).u i z).im)
    (fun i => (branchCl E γ Y ν p).Nxi i x z)
    (fun j => noiseCoef γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      (branchCl E γ Y ν p').G x z * σL ((branchCl E γ Y ν p').G x z)) p j) hXP
    (fun j => by
      have h := PR.1 j
      rw [loc_nz_congr γ hev j, PW.1 j, hP.2.1 j, hnC j] at h
      rw [hσ, hσ] at h
      rw [← h])
    (by
      have h := PR.2
      rw [loc_gen_congr γ hev, PW.2, hP.2.2, (loc_resp hst x x z).2.2.2.2.2] at h
      simp only [hP.2.1, hnC] at h
      conv_lhs at h => simp only [hσ]
      rw [← h])
  refine ⟨hXP, K.1, ?_⟩
  rw [K.2]

/-- `𝔪c_a = βy_a²`. -/
private theorem loc_mc (d : RespData l) (hm : 0 < d.m) (x : Site l) :
    d.m * d.mass x = d.β * d.y x ^ 2 := by
  simp only [RespData.mass, RespData.h]
  have := hm.ne'
  field_simp

/-- `‖A‖ ≤ t ≤ t'` gives `‖A‖ ≤ t'`. -/
private theorem loc_op_mono {A : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (hA : OpNormLe A t)
    (ht : 0 ≤ t) (htt : t ≤ t') : OpNormLe A t' := by
  intro x
  refine (hA x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact pow_le_pow_left₀ ht htt 2

/-- Rows of a sandwich: `∑_b|(CMC)_ab|² ≤ ∑_k|C_ak|²|M_k|²` for diagonal `M`. -/
private theorem loc_row_sand (d : RespData l) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (η : Site l → ℂ) (a : Site l) :
    ∑ b, ‖(d.C * diagonal η * d.C) a b‖ ^ 2 ≤ ∑ k, ‖d.C a k‖ ^ 2 * ‖η k‖ ^ 2 := by
  have hCT : d.Cᵀ = d.C := by
    ext x z
    rw [transpose_apply, hsym]
  have h := hop (fun k => d.C a k * η k)
  rw [one_pow, one_mul] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [loc_mdm]
    simp only [mulVec, dotProduct]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by rw [hsym k b]; ring
  · exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, mul_pow]

/-- The drift error of (13.12) for `X = βGσ(G)`: under `XP = CσC` with `P = βy_ay_b` and the
drift `𝓛X = −X + (𝒜σC + Cσ𝒜 + ∑ⱼN(j)σN(j))/P`, `‖𝓛X + X − X²‖ ≤ 2t + 2√s + s` by the Schur test
with weights `√βy_a`. -/
private theorem loc_driftX (d : RespData l) (σ : ℂ →+* ℂ) (hreal : ∀ r : ℝ, σ r = r)
    (hnorm : ∀ w, ‖σ w‖ = ‖w‖) {s t : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hc : ∀ x, 0 < d.mass x) (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hdet : IsUnit (1 - d.Qd).det)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (ht : 0 ≤ t) (hVc : OpNormLe d.Vc t)
    (hVsym : ∀ x z, d.Vc z x = d.Vc x z)
    (X gX : Matrix (Site l) (Site l) ℂ)
    (hXP : ∀ x z, X x z * ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) = d.C x z * σ (d.C x z))
    (hgX : ∀ x z, gX x z = -X x z + (((d.C * d.Vc * d.C) x z * σ (d.C x z) +
      d.C x z * σ ((d.C * d.Vc * d.C) x z)) + ∑ j, d.Nxi j x z * σ (d.Nxi j x z)) /
        ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ))) :
    OpNormLe (gX - (-X + X * X)) (2 * t + 2 * Real.sqrt s + s) := by
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu 0)
  have hP : ∀ x z, ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) = ((d.β * d.y x * d.y z : ℝ) : ℂ) :=
    fun x z => by push_cast; ring
  have hPpos : ∀ x z, 0 < d.β * d.y x * d.y z := fun x z => by
    have := hy x
    have := hy z
    positivity
  have hP0 : ∀ x z, ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) ≠ 0 := fun x z => by
    rw [hP]
    exact Complex.ofReal_ne_zero.2 (hPpos x z).ne'
  set N1 : Site l → Matrix (Site l) (Site l) ℂ := fun j => d.C * diagonal (d.u j) * d.C with hN1
  have hN : ∀ j x z, d.Nxi j x z = d.N0 j x z + N1 j x z := fun j x z => by
    simp only [RespData.Nxi, RespData.N0, Matrix.neg_apply, loc_mdm, hN1]
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [loc_u_eq d hdet]
    ring
  -- `P(X²)_xz = ∑ⱼN⁰(j)σN⁰(j)`
  have hX2 : ∀ x z, (X * X) x z * ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) =
      ∑ j, d.N0 j x z * σ (d.N0 j x z) := fun x z => by
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hX' : ∀ a b, X a b = d.C a b * σ (d.C a b) / ((d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ)) :=
      fun a b => by rw [eq_div_iff (hP0 a b), hXP]
    simp only [hX', RespData.N0, Matrix.neg_apply, loc_mdm, RespData.Zdir, mul_ite, ite_mul,
      mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_neg, map_mul, hreal]
    have hmc := loc_mc d hm k
    have hsq : ((Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) ^ 2 = ((d.β * d.y k ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_pos hm (hc k)).le, hmc]
    have hk0 : ((Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hm (hc k))).ne'
    have := hy k
    have hβ' : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
    have hyx : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
    have hyz : (d.y z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy z).ne'
    have hyk : (d.y k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy k).ne'
    push_cast at hsq ⊢
    field_simp
    linear_combination (d.C x k * σ (d.C x k) * d.C k z * σ (d.C k z)) * hsq
  set A := d.C * d.Vc * d.C with hA
  have hCT : d.Cᵀ = d.C := by
    ext x z
    rw [transpose_apply, hsym]
  have hVT : d.Vcᵀ = d.Vc := by
    ext x z
    rw [transpose_apply, hVsym]
  have hAs : ∀ x z, A z x = A x z := fun x z => by
    have : Aᵀ = A := by rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, hCT, hVT,
      Matrix.mul_assoc]
    rw [← this, transpose_apply, this]
  have hsand : ∀ (η : Site l → ℂ) x z, (d.C * diagonal η * d.C) z x =
      (d.C * diagonal η * d.C) x z := fun η x z => by
    simp only [loc_mdm]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym z k, hsym k x]; ring
  have hN0s : ∀ j x z, d.N0 j z x = d.N0 j x z := fun j x z => by
    simp only [RespData.N0, Matrix.neg_apply, hsand]
  have hN1s : ∀ j x z, N1 j z x = N1 j x z := fun j x z => hsand _ x z
  -- the entries of the error
  set S : Site l → Site l → ℝ := fun x z => (2 * ‖A x z‖ * ‖d.C x z‖ +
    ∑ j, (2 * ‖d.N0 j x z‖ * ‖N1 j x z‖ + ‖N1 j x z‖ ^ 2)) / (d.β * d.y x * d.y z) with hS
  have hT : ∀ x z, ‖(gX - (-X + X * X)) x z‖ ≤ S x z := fun x z => by
    have hXX : (X * X) x z = (∑ j, d.N0 j x z * σ (d.N0 j x z)) /
        ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) := by rw [eq_div_iff (hP0 x z), hX2]
    have e : (gX - (-X + X * X)) x z = ((A x z * σ (d.C x z) + d.C x z * σ (A x z)) +
        ∑ j, (d.N0 j x z * σ (N1 j x z) + N1 j x z * σ (d.N0 j x z) +
          N1 j x z * σ (N1 j x z))) / ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)) := by
      rw [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, hgX, hXX]
      have e2 : (∑ j, d.Nxi j x z * σ (d.Nxi j x z)) - ∑ j, d.N0 j x z * σ (d.N0 j x z) =
          ∑ j, (d.N0 j x z * σ (N1 j x z) + N1 j x z * σ (d.N0 j x z) +
            N1 j x z * σ (N1 j x z)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hN, map_add]; ring
      rw [← e2]
      field_simp
      ring
    rw [e, norm_div, hP, Complex.norm_real, Real.norm_of_nonneg (hPpos x z).le, hS]
    refine div_le_div_of_nonneg_right ?_ (hPpos x z).le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, hnorm, hnorm]
      ring
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have h1 := norm_add_le (d.N0 j x z * σ (N1 j x z) + N1 j x z * σ (d.N0 j x z))
        (N1 j x z * σ (N1 j x z))
      have h2 := norm_add_le (d.N0 j x z * σ (N1 j x z)) (N1 j x z * σ (d.N0 j x z))
      rw [norm_mul, norm_mul, hnorm, hnorm] at h2
      rw [norm_mul, hnorm] at h1
      nlinarith
  have hSs : ∀ x z, S z x = S x z := fun x z => by
    simp only [hS, hAs x z, hsym x z, hN0s, hN1s]
    ring_nf
  -- the row bounds
  have hAr : ∀ x, ∑ z, ‖A x z‖ ^ 2 ≤ t ^ 2 * (d.m * d.mass x) := fun x => by
    have hPT := loc_op_T (loc_op_mul hVc hop)
    rw [mul_one] at hPT
    have h := hPT (fun k => d.C x k)
    rw [hrow x] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hA, Matrix.mul_assoc, mulVec, dotProduct, transpose_apply]
    rw [Matrix.mul_apply]
    simp only [mul_comm]
  have hN0r : ∀ x, ∑ z, ∑ j, ‖d.N0 j x z‖ ^ 2 = d.m * d.mass x := fun x => by
    rw [Finset.sum_comm, ← hrow x]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [loc_N0norm d hm hc, ← Finset.sum_div, ← Finset.mul_sum, hrow j]
    have := (hc j).ne'
    have := hm.ne'
    field_simp
  have hN1r : ∀ x, ∑ z, ∑ j, ‖N1 j x z‖ ^ 2 ≤ s * (d.m * d.mass x) := fun x => by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ z, ‖N1 j x z‖ ^ 2 ≤ ∑ j, ∑ k, ‖d.C x k‖ ^ 2 * ‖d.u j k‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => loc_row_sand d hsym hop (d.u j) x
      _ = ∑ k, ‖d.C x k‖ ^ 2 * ∑ j, ‖d.u j k‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ ≤ ∑ k, ‖d.C x k‖ ^ 2 * s := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hu k) (sq_nonneg _)
      _ = s * (d.m * d.mass x) := by rw [← Finset.sum_mul, hrow x, mul_comm]
  have hcs : ∀ {ι : Type _} [Fintype ι] (f g : ι → ℝ) (F G : ℝ), 0 ≤ F → 0 ≤ G →
      (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) → ∑ i, f i ^ 2 ≤ F ^ 2 → ∑ i, g i ^ 2 ≤ G ^ 2 →
      ∑ i, f i * g i ≤ F * G := fun f g F G hF hG hf hg h1 h2 => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have h3 : (∑ i, f i * g i) ^ 2 ≤ (F * G) ^ 2 := by
      refine h.trans ?_
      rw [mul_pow]
      exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h3
  have hw : ∀ x, 0 < Real.sqrt d.β * d.y x := fun x => mul_pos (Real.sqrt_pos.2 hβ) (hy x)
  have hrowS : ∀ x, ∑ z, S x z * (Real.sqrt d.β * d.y z) ≤
      (2 * t + 2 * Real.sqrt s + s) * (Real.sqrt d.β * d.y x) := fun x => by
    have hmc := loc_mc d hm x
    have hmc0 : 0 ≤ d.m * d.mass x := (mul_pos hm (hc x)).le
    have hsm : Real.sqrt (d.m * d.mass x) ^ 2 = d.m * d.mass x := Real.sq_sqrt hmc0
    have e : ∀ z, S x z * (Real.sqrt d.β * d.y z) = (2 * ‖A x z‖ * ‖d.C x z‖ +
        ∑ j, (2 * ‖d.N0 j x z‖ * ‖N1 j x z‖ + ‖N1 j x z‖ ^ 2)) / (Real.sqrt d.β * d.y x) :=
      fun z => by
        have hDw : d.β * d.y x * d.y z = (Real.sqrt d.β * d.y x) * (Real.sqrt d.β * d.y z) := by
          rw [mul_mul_mul_comm, Real.mul_self_sqrt hβ.le]
          ring
        have h1 := (hw x).ne'
        have h2 := (hw z).ne'
        have h3 := (hy x).ne'
        have h4 := (hy z).ne'
        rw [hS]
        dsimp only
        rw [hDw]
        field_simp
    simp only [e, ← Finset.sum_div]
    rw [div_le_iff₀ (hw x)]
    have h1 : ∑ z, ‖A x z‖ * ‖d.C x z‖ ≤ t * Real.sqrt (d.m * d.mass x) *
        Real.sqrt (d.m * d.mass x) := by
      refine hcs _ _ _ _ (by positivity) (Real.sqrt_nonneg _) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) ?_ ?_
      · rw [mul_pow, hsm]
        exact hAr x
      · rw [hsm, hrow x]
    have h2 : ∑ z, ∑ j, ‖d.N0 j x z‖ * ‖N1 j x z‖ ≤ Real.sqrt (d.m * d.mass x) *
        (Real.sqrt s * Real.sqrt (d.m * d.mass x)) := by
      simp only [← Fintype.sum_prod_type']
      refine hcs _ _ _ _ (Real.sqrt_nonneg _) (by positivity) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) ?_ ?_
      · rw [hsm, ← hN0r x]
        exact le_of_eq (Fintype.sum_prod_type' (fun z j => ‖d.N0 j x z‖ ^ 2))
      · rw [mul_pow, hsm, Real.sq_sqrt hs]
        exact (Fintype.sum_prod_type' (fun z j => ‖N1 j x z‖ ^ 2)).trans_le (hN1r x)
    have h3 := hN1r x
    have e2 : ∑ z, (2 * ‖A x z‖ * ‖d.C x z‖ + ∑ j, (2 * ‖d.N0 j x z‖ * ‖N1 j x z‖ +
        ‖N1 j x z‖ ^ 2)) = 2 * (∑ z, ‖A x z‖ * ‖d.C x z‖) +
        2 * (∑ z, (∑ j, ‖d.N0 j x z‖ * ‖N1 j x z‖)) + ∑ z, ∑ j, ‖N1 j x z‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
      ring_nf
    rw [e2]
    have e3 : (2 * t + 2 * Real.sqrt s + s) * (Real.sqrt d.β * d.y x) *
        (Real.sqrt d.β * d.y x) = (2 * t + 2 * Real.sqrt s + s) * (d.m * d.mass x) := by
      rw [hmc, mul_assoc, show (Real.sqrt d.β * d.y x) * (Real.sqrt d.β * d.y x) =
        d.β * d.y x ^ 2 by rw [mul_mul_mul_comm, Real.mul_self_sqrt hβ.le]; ring]
    rw [e3]
    have : Real.sqrt (d.m * d.mass x) * Real.sqrt (d.m * d.mass x) = d.m * d.mass x := by
      rw [← sq, hsm]
    nlinarith [Real.sqrt_nonneg s]
  refine loc_schur S (fun x => Real.sqrt d.β * d.y x) _ hw hT hrowS fun z => ?_
  refine le_trans (le_of_eq ?_) (hrowS z)
  exact Finset.sum_congr rfl fun x _ => by rw [hSs]

/-- Both brackets of (13.12) for `X = βGσ(G)` with noise `dX(j) = (N(j)σC + CσN(j))/P`:
`‖∑ⱼdX(j)ᴴdX(j)‖, ‖∑ⱼdX(j)dX(j)ᴴ‖ ≤ 8C₀²ε^{2/3}`. -/
private theorem loc_brX (d : RespData l) (σ : ℂ →+* ℂ) (hnorm : ∀ w, ‖σ w‖ = ‖w‖)
    (hinv : ∀ w, σ (σ w) = w) {C₀ : ℝ} (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hc : ∀ x, 0 < d.mass x) (hsym : ∀ x z, d.C z x = d.C x z)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hS : L2cLe d.mass d.S C₀)
    (hM : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2)
    (hJ : ∀ x, ∑ z, ‖d.C x z‖ ^ 4 / d.mass z ≤ d.m ^ 2 * d.mass x ^ 2 * d.J 0)
    (hε : 0 ≤ d.J 0 / d.m) (nX : Site l → Matrix (Site l) (Site l) ℂ)
    (hnX : ∀ j x z, nX j x z = (d.Nxi j x z * σ (d.C x z) + d.C x z * σ (d.Nxi j x z)) /
      ((d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ))) :
    OpNormLe (∑ j, (nX j)ᴴ * nX j) (8 * C₀ ^ 2 * (d.J 0 / d.m) ^ (2 / 3 : ℝ)) ∧
      OpNormLe (∑ j, nX j * (nX j)ᴴ) (8 * C₀ ^ 2 * (d.J 0 / d.m) ^ (2 / 3 : ℝ)) := by
  set ε := d.J 0 / d.m with hεd
  have he : 0 ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε _
  have hpos : 0 ≤ 8 * C₀ ^ 2 * ε ^ (2 / 3 : ℝ) := by positivity
  have hPn : ∀ x z, ‖(d.β : ℂ) * (d.y x : ℂ) * (d.y z : ℂ)‖ = d.β * d.y x * d.y z := fun x z => by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (hy x).le, Real.norm_of_nonneg (hy z).le]
  have hPpos : ∀ x z, 0 < d.β * d.y x * d.y z := fun x z => by
    have := hy x
    have := hy z
    positivity
  have hNs : ∀ j x z, d.Nxi j z x = d.Nxi j x z := fun j x z => by
    simp only [RespData.Nxi, Matrix.neg_apply, loc_mdm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hsym z k, hsym k x]; ring
  have hq : ∀ x : Site l → ℂ, ∑ j, ∑ a, ‖(nX j *ᵥ x) a‖ ^ 2 ≤
      8 * C₀ ^ 2 * ε ^ (2 / 3 : ℝ) * ∑ a, ‖x a‖ ^ 2 := fun x => by
    have hrowa : ∀ a, ∑ j, ‖(nX j *ᵥ x) a‖ ^ 2 ≤ 8 * C₀ ^ 2 * ε ^ (2 / 3 : ℝ) *
        ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y b ^ 2) := fun a => by
      set q1 : Site l → ℂ := fun b => σ (d.C a b) * x b / ((d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ))
        with hq1
      set q2 : Site l → ℂ := fun b => σ (d.C a b * x b / ((d.β : ℂ) * (d.y a : ℂ) * (d.y b : ℂ)))
        with hq2
      have e : ∀ j, (nX j *ᵥ x) a = (∑ b, d.Nxi j a b * q1 b) + σ (∑ b, d.Nxi j a b * q2 b) :=
        fun j => by
          simp only [mulVec, dotProduct, hnX, map_sum, map_mul, hinv, hq1, hq2,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      have hqn : ∀ b, ‖q1 b‖ ^ 2 = ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2 ∧
          ‖q2 b‖ ^ 2 = ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2 := fun b => by
        constructor
        · rw [hq1]
          dsimp only
          rw [norm_div, norm_mul, hnorm, hPn, div_pow, mul_pow]
        · rw [hq2]
          dsimp only
          rw [hnorm, norm_div, norm_mul, hPn, div_pow, mul_pow]
      have i1 := loc_int d hm hc hS hM hJ hε a q1
      have i2 := loc_int d hm hc hS hM hJ hε a q2
      have hQ : ∑ z, ‖q1 z‖ ^ 2 = ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2 :=
        Finset.sum_congr rfl fun b _ => (hqn b).1
      have hQ2 : ∑ z, ‖q2 z‖ ^ 2 = ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2 :=
        Finset.sum_congr rfl fun b _ => (hqn b).2
      rw [hQ] at i1
      rw [hQ2] at i2
      have hmc := loc_mc d hm a
      have ef : d.m * d.mass a * ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2 =
          ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y b ^ 2) := by
        rw [hmc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have := (hy a).ne'
        have := (hy b).ne'
        have := hβ.ne'
        field_simp
      calc ∑ j, ‖(nX j *ᵥ x) a‖ ^ 2 ≤ ∑ j, (2 * ‖∑ b, d.Nxi j a b * q1 b‖ ^ 2 +
            2 * ‖∑ b, d.Nxi j a b * q2 b‖ ^ 2) := Finset.sum_le_sum fun j _ => by
              rw [e j]
              refine (loc_sq_add _ _).trans_eq ?_
              rw [hnorm]
        _ = 2 * (∑ j, ‖∑ b, d.Nxi j a b * q1 b‖ ^ 2) + 2 * ∑ j, ‖∑ b, d.Nxi j a b * q2 b‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 2 * (2 * C₀ ^ 2 * d.m * d.mass a * ε ^ (2 / 3 : ℝ) * ∑ b, ‖d.C a b‖ ^ 2 *
              ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2) + 2 * (2 * C₀ ^ 2 * d.m * d.mass a *
              ε ^ (2 / 3 : ℝ) * ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2) := by
            linarith
        _ = 8 * C₀ ^ 2 * ε ^ (2 / 3 : ℝ) *
              (d.m * d.mass a * ∑ b, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y a * d.y b) ^ 2) := by
            ring
        _ = _ := by rw [ef]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun a _ => hrowa a).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcol : ∑ a, ‖d.C a b‖ ^ 2 = d.β * d.y b ^ 2 := by
      rw [← loc_mc d hm b, ← hrow b]
      exact Finset.sum_congr rfl fun a _ => by rw [hsym]
    have e : ∑ a, ‖d.C a b‖ ^ 2 * ‖x b‖ ^ 2 / (d.β * d.y b ^ 2) =
        (∑ a, ‖d.C a b‖ ^ 2) * ‖x b‖ ^ 2 / (d.β * d.y b ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [e, hcol]
    have := (hy b).ne'
    have := hβ.ne'
    field_simp
  refine ⟨loc_bracket nX _ hpos hq, loc_bracket' nX _ hpos (fun j a b => ?_) hq⟩
  rw [hnX, hnX, hNs, hsym]
  ring

/-- `𝒱 = diagonal v + B` is symmetric when `C` is. -/
private theorem loc_Vsym (d : RespData l) (hsym : ∀ x z, d.C z x = d.C x z) (x z : Site l) :
    d.Vc z x = d.Vc x z := by
  simp only [RespData.Vc, Matrix.add_apply, diagonal_apply, RespData.B, Matrix.sum_apply,
    Matrix.sub_apply, diagonal_mul, mul_diagonal]
  congr 1
  · by_cases h : z = x
    · rw [h]
    · simp only [h, Ne.symm h, ite_false]
  · exact Finset.sum_congr rfl fun j _ => by rw [hsym z x]; ring

/-- (13.12) at a branch without gap, for `X = Q` and `X = 𝒫^♮`:
`dX = (−X + X² + R_X)ds + dM_X`, `‖R_X‖ ≲ ‖v‖_∞ + √ε + ε`, both brackets `≲ b₂`. -/
theorem cl_analytic (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState E γ Y a C₀ 𝔟 ν U p →
    let d := branchCl E γ Y ν p
    let ε := d.J 0 / d.m
    ∀ X : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ,
      (X = (fun p' => analyticQ (branchCl E γ Y ν p').G (branchCl E γ Y ν p').β) ∨
        X = fun p' => pNat (branchCl E γ Y ν p')) →
      OpNormLe (genM γ X p - (-X p + X p * X p)) (C * (supNorm d.v + Real.sqrt ε + ε)) ∧
      OpNormLe (∑ j, (noiseM γ X p j)ᴴ * noiseM γ X p j) (C * (ε ^ (2 / 3 : ℝ) + ε)) ∧
      OpNormLe (∑ j, noiseM γ X p j * (noiseM γ X p j)ᴴ) (C * (ε ^ (2 / 3 : ℝ) + ε)) := by
  obtain ⟨CW, hCW, hF⟩ := loc_facts C₀ a hC₀ ha
  refine ⟨4 + 5 * CW + 2 * Real.sqrt CW + 8 * C₀ ^ 2, by positivity, ?_⟩
  intro l _ E γ Y 𝔟 ν U p hst d ε X hX
  obtain ⟨hm, hc, hsym, hop, -, hrow, hdet, hS, hu, hB, hM, hJ, hε⟩ := hF l E γ Y 𝔟 ν U p hst
  have ⟨hγ, hY, _, hν, hp, _⟩ := hst
  have hy := (loc_wardU hγ hY hν hp).2.2
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  set K := 4 + 5 * CW + 2 * Real.sqrt CW + 8 * C₀ ^ 2 with hK
  have hsv : 0 ≤ supNorm d.v := Real.iSup_nonneg fun x => norm_nonneg _
  have hsq : 0 ≤ CW * Real.sqrt ε := mul_nonneg hCW.le (Real.sqrt_nonneg _)
  have hVc : OpNormLe d.Vc (2 * (supNorm d.v + CW * Real.sqrt ε)) :=
    loc_op_add hsv hsq (loc_op_diag d.v) hB
  have he : 0 ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε _
  have key : ∀ (σL : ℂ →L[ℝ] ℂ) (σ : ℂ →+* ℂ), (∀ w, σL w = σ w) → (∀ r : ℝ, σ r = r) →
      (∀ w, ‖σ w‖ = ‖w‖) → (∀ w, σ (σ w) = w) →
      X = (fun p' => of fun x z => (((branchCl E γ Y ν p').β : ℝ) : ℂ) *
        (branchCl E γ Y ν p').G x z * σL ((branchCl E γ Y ν p').G x z)) →
      OpNormLe (genM γ X p - (-X p + X p * X p)) (K * (supNorm d.v + Real.sqrt ε + ε)) ∧
      OpNormLe (∑ j, (noiseM γ X p j)ᴴ * noiseM γ X p j) (K * (ε ^ (2 / 3 : ℝ) + ε)) ∧
      OpNormLe (∑ j, noiseM γ X p j * (noiseM γ X p j)ᴴ) (K * (ε ^ (2 / 3 : ℝ) + ε)) := by
    intro σL σ hσ hreal hnorm hinv hXe
    subst hXe
    have Xc := fun x z => loc_Xcalc hst σL σ hσ hreal x z
    have hD := loc_driftX d σ hreal hnorm hm hβ hy hc hsym hop hrow hdet hu (by positivity) hVc
      (loc_Vsym d hsym) _ _ (fun x z => (Xc x z).1) (fun x z => (Xc x z).2.2)
    have hBr := loc_brX d σ hnorm hinv hm hβ hy hc hsym hrow hS hM hJ hε _
      (fun j x z => (Xc x z).2.1 j)
    have hs : 0 ≤ CW * ε := mul_nonneg hCW.le hε
    have hsqs : Real.sqrt (CW * ε) = Real.sqrt CW * Real.sqrt ε := Real.sqrt_mul hCW.le ε
    refine ⟨loc_op_mono hD (by positivity) ?_, loc_op_mono hBr.1 (by positivity) ?_,
      loc_op_mono hBr.2 (by positivity) ?_⟩
    · rw [hsqs, hK]
      have a1 := Real.sqrt_nonneg CW
      have a2 := Real.sqrt_nonneg ε
      have a3 : 0 ≤ CW * supNorm d.v := mul_nonneg hCW.le hsv
      have a4 : 0 ≤ Real.sqrt CW * supNorm d.v := mul_nonneg a1 hsv
      have a5 : 0 ≤ C₀ ^ 2 * supNorm d.v := by positivity
      have a6 : 0 ≤ CW * Real.sqrt ε := mul_nonneg hCW.le a2
      have a7 : 0 ≤ Real.sqrt CW * ε := mul_nonneg a1 hε
      have a8 : 0 ≤ C₀ ^ 2 * Real.sqrt ε := by positivity
      have a9 : 0 ≤ C₀ ^ 2 * ε := by positivity
      have a10 : 0 ≤ Real.sqrt CW * Real.sqrt ε := mul_nonneg a1 a2
      nlinarith
    · rw [hK]
      have : 0 ≤ C₀ ^ 2 * ε := by positivity
      nlinarith [mul_nonneg hCW.le he, mul_nonneg (Real.sqrt_nonneg CW) he,
        mul_nonneg hCW.le hε, mul_nonneg (Real.sqrt_nonneg CW) hε]
    · rw [hK]
      have : 0 ≤ C₀ ^ 2 * ε := by positivity
      nlinarith [mul_nonneg hCW.le he, mul_nonneg (Real.sqrt_nonneg CW) he,
        mul_nonneg hCW.le hε, mul_nonneg (Real.sqrt_nonneg CW) hε]
  rcases hX with hX | hX
  · refine key (ContinuousLinearMap.id ℝ ℂ) (RingHom.id ℂ) (fun w => rfl) (fun r => rfl)
      (fun w => rfl) (fun w => rfl) ?_
    rw [hX]
    funext p'
    ext x z
    simp only [analyticQ, of_apply, ContinuousLinearMap.id_apply]
    ring
  · refine key (Complex.conjCLE : ℂ →L[ℝ] ℂ) (starRingEnd ℂ) (fun w => rfl)
      (fun r => Complex.conj_ofReal r) (fun w => Complex.norm_conj w)
      (fun w => Complex.conj_conj w) ?_
    rw [hX]
    funext p'
    ext x z
    simp only [pNat, of_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    rw [mul_assoc, Complex.mul_conj']
    push_cast
    ring

end Anderson2D.Evol
