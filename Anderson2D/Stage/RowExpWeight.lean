module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Anderson2D.Warm.Column
public import Anderson2D.Return.TransferSquares
public import Anderson2D.Stage.UnitFrame

/-!
# The exponential weights of the row tests

The weights `h(r) = exp((δζr)^b)` and `w(r) = (δζr)^{400}h(r)^τ` of §14.5 of Proposition 8
[wa:prop]: subadditivity of the exponent, the one-step moments, the two-step sums with the constants
`6` for `h²` and `8` for the tests (14.11) [wa:high] and (14.12) [wa:decline], the bound
`w ≲ h^{2τ}`, the interpolation of the column errors of (8.3) [eq-A11-11-428] between no weight and
the weight `h`, and the decline of the weights along a stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The weights -/

/-- `(u + v)^b ≤ u^b + (2^b − 1)v^b` for `0 ≤ v ≤ u` and `0 < b ≤ 1`: adding the shorter length
costs at most `(2^b − 1)v^b` in the exponent (§14.5). -/
theorem rowExpWeight_pow_add {b u v : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hv : 0 ≤ v) (hvu : v ≤ u) :
    (u + v) ^ b ≤ u ^ b + (2 ^ b - 1) * v ^ b := by
  rcases hv.eq_or_lt with rfl | hv0
  · simp [Real.zero_rpow hb0.ne']
  have hu : 0 < u := hv0.trans_le hvu
  have hc := (Real.concaveOn_rpow hb0.le hb1).2
  have hm : ∀ x : ℝ, 0 ≤ x → x ∈ Set.Ici (0 : ℝ) := fun x hx => hx
  have hs : 0 ≤ (u - v) / u := div_nonneg (by linarith) hu.le
  have ht : 0 ≤ v / u := by positivity
  have hst : (u - v) / u + v / u = 1 := by field_simp; ring
  have h1 := hc (hm v hv) (hm (u + v) (by positivity)) hs ht hst
  have h2 := hc (hm v hv) (hm (u + v) (by positivity)) ht hs (by rw [add_comm]; exact hst)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (u - v) / u * v + v / u * (u + v) = 2 * v := by field_simp; ring
  have e2 : v / u * v + (u - v) / u * (u + v) = u := by field_simp; ring
  rw [e1, Real.mul_rpow (by norm_num) hv] at h1
  rw [e2] at h2
  have e3 : (u - v) / u * v ^ b + v / u * (u + v) ^ b +
      (v / u * v ^ b + (u - v) / u * (u + v) ^ b) = v ^ b + (u + v) ^ b := by
    linear_combination (v ^ b + (u + v) ^ b) * hst
  linarith

/-- `2^b − 1 ≤ 3^b − 1` and `0 ≤ 2^b − 1` for `b ≥ 0`. -/
theorem rowExpWeight_sigma {b : ℝ} (hb0 : 0 ≤ b) :
    0 ≤ (2 : ℝ) ^ b - 1 ∧ (2 : ℝ) ^ b - 1 ≤ 3 ^ b - 1 := by
  have h1 : (1 : ℝ) ≤ 2 ^ b := Real.one_le_rpow (by norm_num) hb0
  have h2 : (2 : ℝ) ^ b ≤ 3 ^ b := Real.rpow_le_rpow (by norm_num) (by norm_num) hb0
  constructor <;> linarith

/-- `h(r)^s = exp(s(δζr)^b)`. -/
theorem rowExpWeight_rowH_rpow (δ ζ b r s : ℝ) :
    rowH δ ζ b r ^ s = Real.exp (s * (δ * ζ * r) ^ b) := by
  rw [rowH, ← Real.exp_mul, mul_comm]

/-- `h(r) > 0`. -/
theorem rowExpWeight_rowH_pos (δ ζ b r : ℝ) : 0 < rowH δ ζ b r := Real.exp_pos _

/-- `h(r) ≥ 1`. -/
theorem rowExpWeight_one_le_rowH {δ ζ r : ℝ} (b : ℝ) (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r) :
    1 ≤ rowH δ ζ b r :=
  Real.one_le_exp (Real.rpow_nonneg (mul_nonneg ha hr) _)

/-- `log h(r) = (δζr)^b`. -/
theorem rowExpWeight_log_rowH (δ ζ b r : ℝ) : Real.log (rowH δ ζ b r) = (δ * ζ * r) ^ b :=
  Real.log_exp _

/-- `h` is monotone in the scaled length `δζr`. -/
theorem rowExpWeight_rowH_le {δ ζ δ' ζ' b r r' : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ δ * ζ * r)
    (h : δ * ζ * r ≤ δ' * ζ' * r') : rowH δ ζ b r ≤ rowH δ' ζ' b r' :=
  Real.exp_le_exp.2 (Real.rpow_le_rpow hr h hb)

/-- `w(r) ≥ 0`. -/
theorem rowExpWeight_rowWt_nonneg {δ ζ r : ℝ} (b τ : ℝ) (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r) :
    0 ≤ rowWt δ ζ b τ r :=
  mul_nonneg (pow_nonneg (mul_nonneg ha hr) _)
    (Real.rpow_nonneg (rowExpWeight_rowH_pos _ _ _ _).le _)

/-- `w` is monotone in the scaled length `δζr`. -/
theorem rowExpWeight_rowWt_le {δ ζ δ' ζ' b τ r r' : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hr : 0 ≤ δ * ζ * r)
    (h : δ * ζ * r ≤ δ' * ζ' * r') : rowWt δ ζ b τ r ≤ rowWt δ' ζ' b τ r' :=
  mul_le_mul (pow_le_pow_left₀ hr h _)
    (Real.rpow_le_rpow (rowExpWeight_rowH_pos _ _ _ _).le (rowExpWeight_rowH_le hb hr h) hτ)
    (Real.rpow_nonneg (rowExpWeight_rowH_pos _ _ _ _).le _) (pow_nonneg (hr.trans h) _)

/-- `w(r)² = (δζr)^{800}h(r)^{2τ}`. -/
theorem rowExpWeight_rowWt_sq (δ ζ b τ r : ℝ) :
    rowWt δ ζ b τ r ^ 2 = (δ * ζ * r) ^ (800 : ℕ) * rowH δ ζ b r ^ (2 * τ) := by
  rw [rowWt, mul_pow, ← pow_mul, ← Real.rpow_mul_natCast (rowExpWeight_rowH_pos _ _ _ _).le]
  norm_num [mul_comm]

/-- Subadditivity for two lengths, the longer one first (§14.5): `h(r) ≤ h(r₁)h(r₂)^σ` for
`r ≤ r₁ + r₂`, `r₂ ≤ r₁` and `σ ≥ 2^b − 1`, in particular for `σ = 3^b − 1`. -/
theorem rowExpWeight_rowH_add {δ ζ b σ r r₁ r₂ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hσ : 2 ^ b - 1 ≤ σ)
    (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r) (h2 : 0 ≤ r₂) (h21 : r₂ ≤ r₁) (h : r ≤ r₁ + r₂) :
    rowH δ ζ b r ≤ rowH δ ζ b r₁ * rowH δ ζ b r₂ ^ σ := by
  rw [rowExpWeight_rowH_rpow, rowH, rowH, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h3 : δ * ζ * r ≤ δ * ζ * r₁ + δ * ζ * r₂ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h ha
  have h4 := rowExpWeight_pow_add hb0 hb1 (mul_nonneg ha h2) (mul_le_mul_of_nonneg_left h21 ha)
  have h5 := Real.rpow_le_rpow (mul_nonneg ha hr) h3 hb0.le
  have h6 := mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg (mul_nonneg ha h2) b)
  linarith

/-- Subadditivity for three lengths, the longest one first (§14.5):
`h(r) ≤ h(r₁)(h(r₂)h(r₃))^σ` for `r ≤ r₁ + r₂ + r₃` and `r₂, r₃ ≤ r₁`. -/
theorem rowExpWeight_rowH_add3 {δ ζ b σ r r₁ r₂ r₃ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hσ : 2 ^ b - 1 ≤ σ) (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r) (h2 : 0 ≤ r₂) (h3 : 0 ≤ r₃) (h21 : r₂ ≤ r₁)
    (h31 : r₃ ≤ r₁) (h : r ≤ r₁ + r₂ + r₃) :
    rowH δ ζ b r ≤ rowH δ ζ b r₁ * (rowH δ ζ b r₂ * rowH δ ζ b r₃) ^ σ := by
  have h12 : 0 ≤ r₁ + r₂ := by linarith
  have h4 := rowExpWeight_rowH_add hb0 hb1 hσ ha hr h3 (by linarith : r₃ ≤ r₁ + r₂) h
  have h5 := rowExpWeight_rowH_add hb0 hb1 hσ ha h12 h2 h21 le_rfl
  have p := rowExpWeight_rowH_pos δ ζ b
  calc rowH δ ζ b r ≤ rowH δ ζ b (r₁ + r₂) * rowH δ ζ b r₃ ^ σ := h4
    _ ≤ rowH δ ζ b r₁ * rowH δ ζ b r₂ ^ σ * rowH δ ζ b r₃ ^ σ :=
        mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (p _).le _)
    _ = _ := by rw [Real.mul_rpow (p _).le (p _).le, mul_assoc]

/-- `(u + v)^{n+1} ≤ u^{n+1} + (n + 1)2^n v u^n` for `0 ≤ v ≤ u`. -/
theorem rowExpWeight_poly_add {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (n : ℕ) :
    (u + v) ^ (n + 1) ≤ u ^ (n + 1) + (n + 1) * 2 ^ n * v * u ^ n := by
  have hu : 0 ≤ u := hv.trans hvu
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (u + v) ^ (n + 1) ≤ 2 ^ (n + 1) * u ^ (n + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 := mul_le_mul_of_nonneg_right ih hu
    have h3 := mul_le_mul_of_nonneg_right h1 hv
    have h4 : (0 : ℝ) ≤ (n + 1) * 2 ^ n * v * u ^ (n + 1) := by positivity
    have e : (u + v) ^ (n + 1 + 1) = (u + v) ^ (n + 1) * u + (u + v) ^ (n + 1) * v := by ring
    rw [e]
    push_cast
    calc (u + v) ^ (n + 1) * u + (u + v) ^ (n + 1) * v
        ≤ (u ^ (n + 1) + (n + 1) * 2 ^ n * v * u ^ n) * u + 2 ^ (n + 1) * u ^ (n + 1) * v :=
          add_le_add h2 h3
      _ = u ^ (n + 1 + 1) +
            ((n + 1) * 2 ^ n * v * u ^ (n + 1) + 2 ^ (n + 1) * v * u ^ (n + 1)) := by ring
      _ ≤ u ^ (n + 1 + 1) + (2 * ((n + 1) * 2 ^ n * v * u ^ (n + 1)) +
            2 ^ (n + 1) * v * u ^ (n + 1)) := by linarith
      _ = _ := by ring

/-- `e^s ≤ 2` for `s ≤ 1/2`. -/
private theorem rowExpWeight_exp_le_two {s : ℝ} (hs : s ≤ 1 / 2) : Real.exp s ≤ 2 := by
  have h7 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
  have h8 := Real.exp_one_lt_d9
  have h9 := (Real.exp_pos (1 / 2)).le
  exact (Real.exp_le_exp.2 hs).trans (by nlinarith)

/-- The constant `C_{400}` of the polynomial ratio bound of §14.5. -/
def rowExpWeight_C : ℝ := 2 ^ (810 : ℕ)

/-- `C_{400} > 0`. -/
theorem rowExpWeight_C_pos : 0 < rowExpWeight_C := by unfold rowExpWeight_C; positivity

/-- The ratio bound of §14.5: for `r ≤ r₁ + r₂`, `r₂ ≤ r₁`, `σ ≥ 2^b − 1` and `0 ≤ τ ≤ 1/4`,
`w(r)² ≤ h(r₂)^{2τσ}(w(r₁)² + C_{400}δζr₂(1 + w(r₁)²))`. -/
theorem rowExpWeight_rowWt_add {δ ζ b τ σ r r₁ r₂ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hσ : 2 ^ b - 1 ≤ σ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r)
    (h2 : 0 ≤ r₂) (h21 : r₂ ≤ r₁) (h : r ≤ r₁ + r₂) :
    rowWt δ ζ b τ r ^ 2 ≤ rowH δ ζ b r₂ ^ (2 * τ * σ) *
      (rowWt δ ζ b τ r₁ ^ 2 + rowExpWeight_C * (δ * ζ) * r₂ * (1 + rowWt δ ζ b τ r₁ ^ 2)) := by
  have p := rowExpWeight_rowH_pos δ ζ b
  have h1 : 0 ≤ r₁ := h2.trans h21
  set u := δ * ζ * r₁ with hu
  set v := δ * ζ * r₂ with hv
  have hu0 : 0 ≤ u := mul_nonneg ha h1
  have hv0 : 0 ≤ v := mul_nonneg ha h2
  have hvu : v ≤ u := mul_le_mul_of_nonneg_left h21 ha
  have hruv : δ * ζ * r ≤ u + v := by
    rw [hu, hv, ← mul_add]; exact mul_le_mul_of_nonneg_left h ha
  have e1 : rowWt δ ζ b τ r₁ ^ 2 = u ^ (800 : ℕ) * rowH δ ζ b r₁ ^ (2 * τ) :=
    rowExpWeight_rowWt_sq _ _ _ _ _
  set W := rowWt δ ζ b τ r₁ ^ 2 with hW
  set H := rowH δ ζ b r₁ ^ (2 * τ) with hH
  have hH0 : 0 < H := Real.rpow_pos_of_pos (p _) _
  have hW0 : 0 ≤ W := sq_nonneg _
  -- the exponential factor
  have hexp : rowH δ ζ b r ^ (2 * τ) ≤ H * rowH δ ζ b r₂ ^ (2 * τ * σ) := by
    have h3 := Real.rpow_le_rpow (p r).le (rowExpWeight_rowH_add hb0 hb1 hσ ha hr h2 h21 h)
      (by positivity : 0 ≤ 2 * τ)
    rwa [Real.mul_rpow (p _).le (Real.rpow_nonneg (p _).le _), ← Real.rpow_mul (p _).le,
      mul_comm σ] at h3
  -- the polynomial factor
  obtain ⟨A, hA0, hAC, hpoly⟩ : ∃ A : ℝ, 0 ≤ A ∧ A * 2 ≤ rowExpWeight_C ∧
      (δ * ζ * r) ^ (800 : ℕ) ≤ u ^ (800 : ℕ) + A * v * u ^ (799 : ℕ) := by
    refine ⟨800 * 2 ^ (799 : ℕ), by positivity, ?_,
      (pow_le_pow_left₀ (mul_nonneg ha hr) hruv 800).trans
        ((rowExpWeight_poly_add hv0 hvu 799).trans_eq ?_)⟩
    · have h3 : (0 : ℝ) ≤ 2 ^ (799 : ℕ) := by positivity
      have h4 : ∀ P : ℝ, 800 * P * 2 = P * 1600 := fun P => by ring
      calc (800 : ℝ) * 2 ^ (799 : ℕ) * 2 = 2 ^ (799 : ℕ) * 1600 := h4 _
        _ ≤ 2 ^ (799 : ℕ) * 2 ^ (11 : ℕ) := mul_le_mul_of_nonneg_left (by norm_num) h3
        _ = rowExpWeight_C := by rw [rowExpWeight_C, ← pow_add]
    · norm_num
  have hlow : u ^ (799 : ℕ) * H ≤ 2 * (1 + W) := by
    rcases le_total u 1 with hu1 | hu1
    · have h3 : u ^ (799 : ℕ) ≤ 1 := pow_le_one₀ hu0 hu1
      have h4 : H ≤ 2 := by
        rw [hH, rowExpWeight_rowH_rpow]
        have h5 : u ^ b ≤ 1 := Real.rpow_le_one hu0 hu1 hb0.le
        exact rowExpWeight_exp_le_two (by nlinarith [Real.rpow_nonneg hu0 b])
      nlinarith [mul_le_mul h3 h4 hH0.le zero_le_one]
    · have h3 : u ^ (799 : ℕ) ≤ u ^ (800 : ℕ) := pow_le_pow_right₀ hu1 (by norm_num)
      have h4 := mul_le_mul_of_nonneg_right h3 hH0.le
      rw [← e1] at h4
      linarith
  have hh0 : 0 ≤ rowH δ ζ b r₂ ^ (2 * τ * σ) := Real.rpow_nonneg (p _).le _
  have hmain : (u ^ (800 : ℕ) + A * v * u ^ (799 : ℕ)) * H ≤
      W + rowExpWeight_C * (δ * ζ) * r₂ * (1 + W) := by
    have h3 : A * v * (u ^ (799 : ℕ) * H) ≤ A * v * (2 * (1 + W)) :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    have h4 : A * 2 * (v * (1 + W)) ≤ rowExpWeight_C * (v * (1 + W)) :=
      mul_le_mul_of_nonneg_right hAC (by positivity)
    calc _ = W + A * v * (u ^ (799 : ℕ) * H) := by rw [e1]; ring
      _ ≤ W + A * v * (2 * (1 + W)) := by linarith
      _ = W + A * 2 * (v * (1 + W)) := by ring
      _ ≤ W + rowExpWeight_C * (v * (1 + W)) := by linarith
      _ = _ := by rw [hv]; ring
  have hpos : 0 ≤ u ^ (800 : ℕ) + A * v * u ^ (799 : ℕ) := by positivity
  rw [rowExpWeight_rowWt_sq]
  calc _ ≤ (u ^ (800 : ℕ) + A * v * u ^ (799 : ℕ)) * (H * rowH δ ζ b r₂ ^ (2 * τ * σ)) :=
        mul_le_mul hpoly hexp (Real.rpow_nonneg (p _).le _) hpos
    _ = rowH δ ζ b r₂ ^ (2 * τ * σ) * ((u ^ (800 : ℕ) + A * v * u ^ (799 : ℕ)) * H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain hh0

/-- One-step bound (§14.5, the splitting at `δζr = 1`): `h(r)^s ≤ e^s + w(r)²` for
`0 ≤ s ≤ 2τ`. -/
theorem rowExpWeight_rowH_le_wt {δ ζ b τ s r : ℝ} (hb0 : 0 ≤ b) (hs0 : 0 ≤ s) (hs : s ≤ 2 * τ)
    (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r) :
    rowH δ ζ b r ^ s ≤ Real.exp s + rowWt δ ζ b τ r ^ 2 := by
  have hu0 : 0 ≤ δ * ζ * r := mul_nonneg ha hr
  rcases le_total (δ * ζ * r) 1 with hu | hu
  · have h1 : rowH δ ζ b r ^ s ≤ Real.exp s := by
      rw [rowExpWeight_rowH_rpow]
      have := mul_le_mul_of_nonneg_left (Real.rpow_le_one hu0 hu hb0) hs0
      exact Real.exp_le_exp.2 (by linarith)
    have := sq_nonneg (rowWt δ ζ b τ r)
    linarith
  · have h1 : rowH δ ζ b r ^ s ≤ rowH δ ζ b r ^ (2 * τ) :=
      Real.rpow_le_rpow_of_exponent_le (rowExpWeight_one_le_rowH b ha hr) hs
    have h2 : (1 : ℝ) ≤ (δ * ζ * r) ^ (800 : ℕ) := one_le_pow₀ hu
    have h3 := le_mul_of_one_le_left
      (Real.rpow_nonneg (rowExpWeight_rowH_pos δ ζ b r).le (2 * τ)) h2
    rw [← rowExpWeight_rowWt_sq] at h3
    have := Real.exp_pos s
    linarith

/-- `w ≲ h^{2τ}` (§14.5): for fixed `τ, b > 0` there is `C` with `w(r) ≤ C h(r)^{2τ}` for every
scale `δζ ≥ 0` and every length `r ≥ 0`. -/
theorem rowExpWeight_rowWt_le_rowH {b τ : ℝ} (hb0 : 0 < b) (hτ0 : 0 < τ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ ζ r : ℝ, 0 ≤ δ * ζ → 0 ≤ r →
      rowWt δ ζ b τ r ≤ C * rowH δ ζ b r ^ (2 * τ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (400 / b)
  have hnb : 400 ≤ n * b := by rwa [div_le_iff₀ hb0] at hn
  refine ⟨1 + n.factorial / τ ^ n, by linarith [show 0 ≤ n.factorial / τ ^ n by positivity],
    fun δ ζ r ha hr => ?_⟩
  have hu0 : 0 ≤ δ * ζ * r := mul_nonneg ha hr
  set u := δ * ζ * r with hu
  have hx0 : 0 ≤ τ * u ^ b := by positivity
  have hE1 : 1 ≤ Real.exp (τ * u ^ b) := Real.one_le_exp hx0
  have h1 : u ^ (400 : ℕ) ≤ (1 + n.factorial / τ ^ n) * Real.exp (τ * u ^ b) := by
    have h2 : (u ^ b) ^ n ≤ n.factorial / τ ^ n * Real.exp (τ * u ^ b) := by
      have h3 := Real.pow_div_factorial_le_exp _ hx0 n
      rw [mul_pow, div_le_iff₀ (by positivity)] at h3
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have h4 : u ^ (400 : ℕ) ≤ 1 + (u ^ b) ^ n := by
      rcases le_total u 1 with h5 | h5
      · have := pow_le_one₀ (n := 400) hu0 h5
        have : 0 ≤ (u ^ b) ^ n := by positivity
        linarith
      · have h6 : u ^ (400 : ℕ) ≤ (u ^ b) ^ n := by
          rw [← Real.rpow_natCast u 400, ← Real.rpow_natCast (u ^ b) n, ← Real.rpow_mul hu0]
          exact Real.rpow_le_rpow_of_exponent_le h5 (by push_cast; linarith)
        linarith
    nlinarith
  have hH : rowH δ ζ b r ^ (2 * τ) = Real.exp (τ * u ^ b) * Real.exp (τ * u ^ b) := by
    rw [rowExpWeight_rowH_rpow, ← Real.exp_add]; congr 1; ring
  rw [rowWt, hH, rowExpWeight_rowH_rpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-! ### One-step moments of a reversible kernel -/

section Kernel

variable {ι : Type*} [Fintype ι]

/-- A reversible Markov kernel `𝒫_xz = c_zD_xz` with a length `r` (§14.5): nonnegative masses `c`,
a nonnegative symmetric density `D` with rows of mass one, and a nonnegative symmetric `r` with the
triangle inequality. -/
structure RowExpWeight_Ker (c : ι → ℝ) (D r : ι → ι → ℝ) : Prop where
  /-- The masses are nonnegative. -/
  c_nonneg : ∀ x, 0 ≤ c x
  /-- The density is nonnegative. -/
  D_nonneg : ∀ x z, 0 ≤ D x z
  /-- The density is symmetric. -/
  D_symm : ∀ x z, D x z = D z x
  /-- The rows have mass one. -/
  row : ∀ x, ∑ z, c z * D x z = 1
  /-- The length is nonnegative. -/
  r_nonneg : ∀ x z, 0 ≤ r x z
  /-- The length is symmetric. -/
  r_symm : ∀ x z, r x z = r z x
  /-- The triangle inequality. -/
  r_tri : ∀ x y z, r x z ≤ r x y + r y z

variable {c : ι → ℝ} {D r : ι → ι → ℝ} {δ ζ b τ σ s K₀ CJ B : ℝ}

/-- `sup_x E_x h(r)^s ≤ e^s + 1` for `0 ≤ s ≤ 2τ`, under the row test of (14.11) [wa:high]. -/
theorem rowExpWeight_moment (hK : RowExpWeight_Ker c D r) (hb0 : 0 ≤ b) (hs0 : 0 ≤ s)
    (hs : s ≤ 2 * τ)
    (ha : 0 ≤ δ * ζ) (hW : ∀ x, ∑ z, c z * D x z * rowWt δ ζ b τ (r x z) ^ 2 ≤ 1) (x : ι) :
    ∑ z, c z * D x z * rowH δ ζ b (r x z) ^ s ≤ Real.exp s + 1 := by
  calc ∑ z, c z * D x z * rowH δ ζ b (r x z) ^ s
      ≤ ∑ z, c z * D x z * (Real.exp s + rowWt δ ζ b τ (r x z) ^ 2) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (rowExpWeight_rowH_le_wt hb0 hs0 hs ha (hK.r_nonneg x z))
          (mul_nonneg (hK.c_nonneg z) (hK.D_nonneg x z))
    _ = (∑ z, c z * D x z) * Real.exp s + ∑ z, c z * D x z * rowWt δ ζ b τ (r x z) ^ 2 := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ _ := by rw [hK.row x, one_mul]; linarith [hW x]

/-- The first one-step bound of §14.5: `sup_x E_x h(r)^s ≤ 3` for `0 ≤ s ≤ min(2τ, 1/2)`; at
`s = 2σ` this is `sup_x E_x h^{2σ} ≤ 3`. -/
theorem rowExpWeight_moment_three (hK : RowExpWeight_Ker c D r) (hb0 : 0 ≤ b) (hs0 : 0 ≤ s)
    (hs : s ≤ 2 * τ) (hs1 : s ≤ 1 / 2) (ha : 0 ≤ δ * ζ)
    (hW : ∀ x, ∑ z, c z * D x z * rowWt δ ζ b τ (r x z) ^ 2 ≤ 1) (x : ι) :
    ∑ z, c z * D x z * rowH δ ζ b (r x z) ^ s ≤ 3 := by
  have := rowExpWeight_moment hK hb0 hs0 hs ha hW x
  have := rowExpWeight_exp_le_two hs1
  linarith

/-- The second one-step bound of §14.5: `sup_x E_x r h(r)^s ≤ K₀ + 2` for `0 ≤ s ≤ min(τ, 1/4)`,
from the displacement moment `E_x r^{400} ≤ K₀` of (14.10) [wa:displacement] at `j = 1` and the row
test. The bound does not depend on `δ`. -/
theorem rowExpWeight_moment_len (hK : RowExpWeight_Ker c D r) (hb0 : 0 ≤ b) (hs0 : 0 ≤ s)
    (hs : s ≤ τ)
    (hs1 : s ≤ 1 / 4) (ha : 0 ≤ δ * ζ)
    (hW : ∀ x, ∑ z, c z * D x z * rowWt δ ζ b τ (r x z) ^ 2 ≤ 1)
    (hV : ∀ x, ∑ z, c z * D x z * r x z ^ (400 : ℕ) ≤ K₀) (x : ι) :
    ∑ z, c z * D x z * (r x z * rowH δ ζ b (r x z) ^ s) ≤ K₀ + 2 := by
  have hp : ∀ z, 0 ≤ c z * D x z := fun z => mul_nonneg (hK.c_nonneg z) (hK.D_nonneg x z)
  have hK0 : 0 ≤ K₀ := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (hp z) (pow_nonneg (hK.r_nonneg x z) _)).trans (hV x)
  have h1 := rowExpWeight_moment_three (s := 2 * s) hK hb0 (by linarith) (by linarith) (by linarith)
    ha hW x
  have h2 : ∀ z, r x z * rowH δ ζ b (r x z) ^ s ≤
      (1 + r x z ^ (400 : ℕ) + rowH δ ζ b (r x z) ^ (2 * s)) / 2 := fun z => by
    have hr := hK.r_nonneg x z
    have h3 : r x z ^ 2 ≤ 1 + r x z ^ (400 : ℕ) := by
      rcases le_total (r x z) 1 with h | h
      · have := pow_le_one₀ (n := 2) hr h
        have := pow_nonneg hr 400
        linarith
      · have := pow_le_pow_right₀ h (by norm_num : 2 ≤ 400)
        linarith
    have h4 : rowH δ ζ b (r x z) ^ (2 * s) = (rowH δ ζ b (r x z) ^ s) ^ 2 := by
      rw [← Real.rpow_mul_natCast (rowExpWeight_rowH_pos _ _ _ _).le]
      congr 1
      push_cast
      ring
    rw [h4]
    nlinarith [sq_nonneg (r x z - rowH δ ζ b (r x z) ^ s)]
  calc _ ≤ ∑ z, c z * D x z * ((1 + r x z ^ (400 : ℕ) + rowH δ ζ b (r x z) ^ (2 * s)) / 2) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h2 z) (hp z)
    _ = ((∑ z, c z * D x z) + (∑ z, c z * D x z * r x z ^ (400 : ℕ)) +
          ∑ z, c z * D x z * rowH δ ζ b (r x z) ^ (2 * s)) / 2 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ _ := by rw [hK.row x]; linarith [hV x]

/-! ### Two successive steps -/

/-- The two-step inequality for `h²`: `h(r_xz)² ≤ h(r_xy)²h(r_yz)^{2σ} + h(r_yz)²h(r_xy)^{2σ}`,
the longer step first. -/
theorem rowExpWeight_rowH_two (hK : RowExpWeight_Ker c D r) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hσ : 2 ^ b - 1 ≤ σ) (ha : 0 ≤ δ * ζ) (x y z : ι) :
    rowH δ ζ b (r x z) ^ 2 ≤ rowH δ ζ b (r x y) ^ 2 * rowH δ ζ b (r y z) ^ (2 * σ) +
      rowH δ ζ b (r y z) ^ 2 * rowH δ ζ b (r x y) ^ (2 * σ) := by
  have p := rowExpWeight_rowH_pos δ ζ b
  have key : ∀ r₁ r₂ : ℝ, 0 ≤ r₂ → r₂ ≤ r₁ → r x z ≤ r₁ + r₂ →
      rowH δ ζ b (r x z) ^ 2 ≤ rowH δ ζ b r₁ ^ 2 * rowH δ ζ b r₂ ^ (2 * σ) := by
    intro r₁ r₂ h2 h21 h
    have h1 := pow_le_pow_left₀ (p _).le
      (rowExpWeight_rowH_add hb0 hb1 hσ ha (hK.r_nonneg x z) h2 h21 h) 2
    rw [mul_pow, ← Real.rpow_mul_natCast (p _).le, Nat.cast_ofNat, mul_comm σ] at h1
    exact h1
  have q1 : 0 ≤ rowH δ ζ b (r x y) ^ 2 * rowH δ ζ b (r y z) ^ (2 * σ) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (p _).le _)
  have q2 : 0 ≤ rowH δ ζ b (r y z) ^ 2 * rowH δ ζ b (r x y) ^ (2 * σ) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (p _).le _)
  rcases le_total (r y z) (r x y) with h | h
  · linarith [key _ _ (hK.r_nonneg y z) h (hK.r_tri x y z)]
  · linarith [key _ _ (hK.r_nonneg x y) h ((hK.r_tri x y z).trans_eq (add_comm _ _))]

/-- The two-step inequality for `w²`, the longer step first (§14.5). -/
theorem rowExpWeight_rowWt_two (hK : RowExpWeight_Ker c D r) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hσ : 2 ^ b - 1 ≤ σ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (ha : 0 ≤ δ * ζ) (x y z : ι) :
    rowWt δ ζ b τ (r x z) ^ 2 ≤
      rowH δ ζ b (r y z) ^ (2 * τ * σ) * (rowWt δ ζ b τ (r x y) ^ 2 +
        rowExpWeight_C * (δ * ζ) * r y z * (1 + rowWt δ ζ b τ (r x y) ^ 2)) +
      rowH δ ζ b (r x y) ^ (2 * τ * σ) * (rowWt δ ζ b τ (r y z) ^ 2 +
        rowExpWeight_C * (δ * ζ) * r x y * (1 + rowWt δ ζ b τ (r y z) ^ 2)) := by
  have p := rowExpWeight_rowH_pos δ ζ b
  have hC := rowExpWeight_C_pos
  have q : ∀ r₁ r₂ : ℝ, 0 ≤ r₂ → 0 ≤ rowH δ ζ b r₂ ^ (2 * τ * σ) * (rowWt δ ζ b τ r₁ ^ 2 +
      rowExpWeight_C * (δ * ζ) * r₂ * (1 + rowWt δ ζ b τ r₁ ^ 2)) := fun r₁ r₂ h2 => by
    have := Real.rpow_nonneg (p r₂).le (2 * τ * σ)
    positivity
  have q1 := q (r x y) (r y z) (hK.r_nonneg y z)
  have q2 := q (r y z) (r x y) (hK.r_nonneg x y)
  rcases le_total (r y z) (r x y) with h | h
  · linarith [rowExpWeight_rowWt_add hb0 hb1 hσ hτ0 hτ1 ha (hK.r_nonneg x z) (hK.r_nonneg y z) h
      (hK.r_tri x y z)]
  · linarith [rowExpWeight_rowWt_add hb0 hb1 hσ hτ0 hτ1 ha (hK.r_nonneg x z) (hK.r_nonneg x y) h
      ((hK.r_tri x y z).trans_eq (add_comm _ _))]

/-- The two-step sum with the weight `h²` in stationarity costs at most `6` one-step sums
(§14.5, by reversing the steps when the second is longer):
`Σ_x c_x Σ_y 𝒫_xy Σ_z 𝒫_yz h(r_xz)² ≤ 6 Σ_x c_x Σ_z 𝒫_xz h(r_xz)²`. -/
theorem rowExpWeight_twoStep_high (hK : RowExpWeight_Ker c D r) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hσ : 2 ^ b - 1 ≤ σ) (hστ : σ ≤ τ) (hσ1 : σ ≤ 1 / 4) (ha : 0 ≤ δ * ζ)
    (hW : ∀ x, ∑ z, c z * D x z * rowWt δ ζ b τ (r x z) ^ 2 ≤ 1) :
    ∑ x, c x * ∑ y, c y * D x y * ∑ z, c z * D y z * rowH δ ζ b (r x z) ^ 2 ≤
      6 * ∑ x, c x * ∑ z, c z * D x z * rowH δ ζ b (r x z) ^ 2 := by
  have hσ0 : 0 ≤ σ := (rowExpWeight_sigma hb0.le).1.trans hσ
  have hc := hK.c_nonneg
  have hD := hK.D_nonneg
  have hm := rowExpWeight_moment_three (s := 2 * σ) hK hb0.le (by linarith) (by linarith)
    (by linarith)
    ha hW
  set S := ∑ x, c x * ∑ z, c z * D x z * rowH δ ζ b (r x z) ^ 2 with hS
  have hA : ∑ x, ∑ y, ∑ z, c x * (c y * D x y) * (c z * D y z) *
      (rowH δ ζ b (r x y) ^ 2 * rowH δ ζ b (r y z) ^ (2 * σ)) ≤ 3 * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h0 : 0 ≤ c x * (c y * D x y) * rowH δ ζ b (r x y) ^ 2 :=
      mul_nonneg (mul_nonneg (hc x) (mul_nonneg (hc y) (hD x y))) (sq_nonneg _)
    calc _ = c x * (c y * D x y) * rowH δ ζ b (r x y) ^ 2 *
          ∑ z, c z * D y z * rowH δ ζ b (r y z) ^ (2 * σ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ c x * (c y * D x y) * rowH δ ζ b (r x y) ^ 2 * 3 := mul_le_mul_of_nonneg_left (hm y) h0
      _ = _ := by ring
  have hB : ∑ x, ∑ y, ∑ z, c x * (c y * D x y) * (c z * D y z) *
      (rowH δ ζ b (r y z) ^ 2 * rowH δ ζ b (r x y) ^ (2 * σ)) =
      ∑ x, ∑ y, ∑ z, c x * (c y * D x y) * (c z * D y z) *
      (rowH δ ζ b (r x y) ^ 2 * rowH δ ζ b (r y z) ^ (2 * σ)) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hK.D_symm x y, hK.D_symm y z, hK.r_symm x y, hK.r_symm y z]
    ring
  calc _ = ∑ x, ∑ y, ∑ z, c x * (c y * D x y) * (c z * D y z) * rowH δ ζ b (r x z) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ ∑ x, ∑ y, ∑ z, (c x * (c y * D x y) * (c z * D y z) *
          (rowH δ ζ b (r x y) ^ 2 * rowH δ ζ b (r y z) ^ (2 * σ)) +
          c x * (c y * D x y) * (c z * D y z) *
          (rowH δ ζ b (r y z) ^ 2 * rowH δ ζ b (r x y) ^ (2 * σ))) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum fun z _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (rowExpWeight_rowH_two hK hb0 hb1 hσ ha x y z)
          (mul_nonneg (mul_nonneg (hc x) (mul_nonneg (hc y) (hD x y)))
            (mul_nonneg (hc z) (hD y z)))
    _ ≤ 6 * S := by
        simp only [Finset.sum_add_distrib]
        rw [hB]
        linarith

/-- The injection of the row test (14.11) [wa:high] (§14.5):
`Σ_y 𝒫_xy Σ_z 𝒫_yz w(r_xz)² ≤ 8`, if the row test holds and `C_{400}δζ(K₀ + 2) ≤ 1/2`. -/
theorem rowExpWeight_twoStep_row (hK : RowExpWeight_Ker c D r) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hσ : 2 ^ b - 1 ≤ σ) (hσ1 : σ ≤ 1 / 4) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (ha : 0 ≤ δ * ζ)
    (hW : ∀ x, ∑ z, c z * D x z * rowWt δ ζ b τ (r x z) ^ 2 ≤ 1)
    (hV : ∀ x, ∑ z, c z * D x z * r x z ^ (400 : ℕ) ≤ K₀)
    (hδ : rowExpWeight_C * (δ * ζ) * (K₀ + 2) ≤ 1 / 2) (x : ι) :
    ∑ y, c y * D x y * ∑ z, c z * D y z * rowWt δ ζ b τ (r x z) ^ 2 ≤ 8 := by
  have hσ0 : 0 ≤ σ := (rowExpWeight_sigma hb0.le).1.trans hσ
  have he0 : 0 ≤ 2 * τ * σ := by positivity
  have heτ : 2 * τ * σ ≤ τ := by nlinarith
  have hc := hK.c_nonneg
  have hD := hK.D_nonneg
  have hC := rowExpWeight_C_pos
  have p := rowExpWeight_rowH_pos δ ζ b
  set e := 2 * τ * σ with hedef
  set κ := rowExpWeight_C * (δ * ζ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have m1 := rowExpWeight_moment_three (s := e) hK hb0.le he0 (by linarith) (by linarith) ha hW
  have m2 := rowExpWeight_moment_len (s := e) hK hb0.le he0 heτ (by linarith) ha hW hV
  have hp : ∀ x z, 0 ≤ c z * D x z := fun x z => mul_nonneg (hc z) (hD x z)
  set w : ι → ι → ℝ := fun x z => rowWt δ ζ b τ (r x z) ^ 2 with hw
  have hw0 : ∀ x z, 0 ≤ w x z := fun x z => sq_nonneg _
  set g : ι → ι → ℝ := fun x z => rowH δ ζ b (r x z) ^ e with hg
  have hg0 : ∀ x z, 0 ≤ g x z := fun x z => Real.rpow_nonneg (p _).le _
  have h1 : ∀ y, ∑ z, c z * D y z * w x z ≤
      (3 * w x y + κ * (K₀ + 2) * (1 + w x y)) + g x y * (1 + κ * r x y * 2) := fun y => by
    calc ∑ z, c z * D y z * w x z ≤ ∑ z, c z * D y z * (g y z * (w x y + κ * r y z * (1 + w x y)) +
          g x y * (w y z + κ * r x y * (1 + w y z))) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            (rowExpWeight_rowWt_two hK hb0 hb1 hσ hτ0 hτ1 ha x y z) (hp y z)
      _ = w x y * (∑ z, c z * D y z * g y z) +
          κ * (1 + w x y) * (∑ z, c z * D y z * (r y z * g y z)) +
          g x y * ((∑ z, c z * D y z * w y z) + κ * r x y * ((∑ z, c z * D y z) +
            ∑ z, c z * D y z * w y z)) := by
          simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ w x y * 3 + κ * (1 + w x y) * (K₀ + 2) + g x y * (1 + κ * r x y * (1 + 1)) := by
          have t1 := mul_le_mul_of_nonneg_left (m1 y) (hw0 x y)
          have t2 := mul_le_mul_of_nonneg_left (m2 y)
            (mul_nonneg hκ0 (add_nonneg zero_le_one (hw0 x y)))
          have t3 : ∑ z, c z * D y z * w y z ≤ 1 := hW y
          have t4 := mul_le_mul_of_nonneg_left (add_le_add (hK.row y).le t3)
            (mul_nonneg hκ0 (hK.r_nonneg x y))
          have t5 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) (hg0 x y)
          exact add_le_add (add_le_add t1 t2) t5
      _ = _ := by ring
  calc _ ≤ ∑ y, c y * D x y * ((3 * w x y + κ * (K₀ + 2) * (1 + w x y)) +
          g x y * (1 + κ * r x y * 2)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (hp x y)
    _ = (3 + κ * (K₀ + 2)) * (∑ y, c y * D x y * w x y) + κ * (K₀ + 2) * (∑ y, c y * D x y) +
          (∑ y, c y * D x y * g x y) + 2 * κ * ∑ y, c y * D x y * (r x y * g x y) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ (3 + κ * (K₀ + 2)) * 1 + κ * (K₀ + 2) * 1 + 3 + 2 * κ * (K₀ + 2) := by
        have hK0 : 0 ≤ K₀ := (Finset.sum_nonneg fun z _ =>
          mul_nonneg (hp x z) (pow_nonneg (hK.r_nonneg x z) _)).trans (hV x)
        have t0 : 0 ≤ κ * (K₀ + 2) := by positivity
        have t1 := mul_le_mul_of_nonneg_left (hW x) (by linarith : 0 ≤ 3 + κ * (K₀ + 2))
        have t2 := mul_le_mul_of_nonneg_left (m2 x) (by linarith : 0 ≤ 2 * κ)
        have t3 := m1 x
        rw [hK.row x]
        linarith
    _ ≤ 8 := by linarith

/-- A Schur bound for a symmetric nonnegative kernel with rows at most `Mc`:
`Σ_zy k_zy F_zG_y ≤ (M/2)(Σ cF² + Σ cG²)`. -/
private theorem rowExpWeight_schur {k : ι → ι → ℝ} {M : ℝ} {F G : ι → ℝ} (hk0 : ∀ z y, 0 ≤ k z y)
    (hks : ∀ z y, k z y = k y z) (hkr : ∀ z, ∑ y, k z y ≤ M * c z) :
    ∑ z, ∑ y, k z y * (F z * G y) ≤ M / 2 * ((∑ z, c z * F z ^ 2) + ∑ z, c z * G z ^ 2) := by
  have h1 : ∀ F : ι → ℝ, ∑ z, ∑ y, k z y * F z ^ 2 ≤ M * ∑ z, c z * F z ^ 2 := fun F => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_mul]
    calc _ ≤ M * c z * F z ^ 2 := mul_le_mul_of_nonneg_right (hkr z) (sq_nonneg _)
      _ = _ := by ring
  have h2 : ∑ z, ∑ y, k z y * G y ^ 2 = ∑ z, ∑ y, k z y * G z ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by rw [hks]
  calc _ ≤ ∑ z, ∑ y, (k z y * F z ^ 2 + k z y * G y ^ 2) / 2 :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ => by
          nlinarith [mul_nonneg (hk0 z y) (sq_nonneg (F z - G y))]
    _ = ((∑ z, ∑ y, k z y * F z ^ 2) + ∑ z, ∑ y, k z y * G y ^ 2) / 2 := by
        simp only [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ _ := by rw [h2]; linarith [h1 F, h1 G]

/-- The injection of the fourth test (14.12) [wa:decline] (§14.5), at the base point `x` with
`f = D_{x·}`: `∫ w⁴ f 𝒫f dc ≤ 8B`, if the fourth test holds with the bound `B ≥ 1`, `J ≤ C_J`, the
row test holds and `C_{400}δζ(K₀ + 2)(2 + C_J) ≤ 1`. -/
theorem rowExpWeight_twoStep_fourth (hK : RowExpWeight_Ker c D r) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hσ : 2 ^ b - 1 ≤ σ) (hσ1 : σ ≤ 1 / 4) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (ha : 0 ≤ δ * ζ)
    (hW : ∀ x, ∑ z, c z * D x z * rowWt δ ζ b τ (r x z) ^ 2 ≤ 1)
    (hV : ∀ x, ∑ z, c z * D x z * r x z ^ (400 : ℕ) ≤ K₀) (hB : 1 ≤ B)
    (hF : ∀ x, ∑ z, c z * rowWt δ ζ b τ (r x z) ^ 4 * D x z ^ 2 ≤ B)
    (hJ : ∀ x, ∑ z, c z * D x z ^ 2 ≤ CJ)
    (hδ : rowExpWeight_C * (δ * ζ) * (K₀ + 2) * (2 + CJ) ≤ 1) (x : ι) :
    ∑ z, c z * rowWt δ ζ b τ (r x z) ^ 4 * D x z * ∑ y, c y * D z y * D x y ≤ 8 * B := by
  have hσ0 : 0 ≤ σ := (rowExpWeight_sigma hb0.le).1.trans hσ
  have he0 : 0 ≤ 2 * τ * σ := by positivity
  have heτ : 2 * τ * σ ≤ τ := by nlinarith
  have hc := hK.c_nonneg
  have hD := hK.D_nonneg
  have hC := rowExpWeight_C_pos
  have p := rowExpWeight_rowH_pos δ ζ b
  set e := 2 * τ * σ with hedef
  set κ := rowExpWeight_C * (δ * ζ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have m1 := rowExpWeight_moment_three (s := e) hK hb0.le he0 (by linarith) (by linarith) ha hW
  have m2 := rowExpWeight_moment_len (s := e) hK hb0.le he0 heτ (by linarith) ha hW hV
  have hp : ∀ x z, 0 ≤ c z * D x z := fun x z => mul_nonneg (hc z) (hD x z)
  have hK0 : 0 ≤ K₀ := (Finset.sum_nonneg fun z _ =>
    mul_nonneg (hp x z) (pow_nonneg (hK.r_nonneg x z) _)).trans (hV x)
  have hCJ : 0 ≤ CJ := (Finset.sum_nonneg fun z _ => mul_nonneg (hc z) (sq_nonneg _)).trans (hJ x)
  set w : ι → ι → ℝ := fun x z => rowWt δ ζ b τ (r x z) ^ 2 with hw
  have hw0 : ∀ x z, 0 ≤ w x z := fun x z => sq_nonneg _
  set g : ι → ι → ℝ := fun x z => rowH δ ζ b (r x z) ^ e with hg
  have hg0 : ∀ x z, 0 ≤ g x z := fun x z => Real.rpow_nonneg (p _).le _
  have hgs : ∀ x z, g x z = g z x := fun x z => by simp only [hg, hK.r_symm x z]
  set f : ι → ℝ := fun z => D x z with hf
  set F : ι → ℝ := fun z => w x z * D x z with hFdef
  have hF0 : ∀ z, 0 ≤ F z := fun z => mul_nonneg (hw0 x z) (hD x z)
  have hFB : ∑ z, c z * F z ^ 2 ≤ B := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) (hF x)
    simp only [hFdef, hw]
    ring
  have hfJ : ∑ z, c z * f z ^ 2 ≤ CJ := hJ x
  -- the shorter second step
  have s1 := rowExpWeight_schur (c := c) (M := 3) (F := F) (G := F)
    (k := fun z y => c z * (c y * D z y * g z y))
    (fun z y => mul_nonneg (hc z) (mul_nonneg (hp z y) (hg0 z y)))
    (fun z y => by rw [hK.D_symm z y, hgs z y]; ring)
    (fun z => by
      rw [← Finset.mul_sum, mul_comm (3 : ℝ)]
      exact mul_le_mul_of_nonneg_left (m1 z) (hc z))
  have hk2 : ∀ z, ∑ y, c z * (c y * D z y * (r z y * g z y)) ≤ (K₀ + 2) * c z := fun z => by
    rw [← Finset.mul_sum, mul_comm (K₀ + 2)]
    exact mul_le_mul_of_nonneg_left (m2 z) (hc z)
  have hk20 : ∀ z y, 0 ≤ c z * (c y * D z y * (r z y * g z y)) := fun z y =>
    mul_nonneg (hc z) (mul_nonneg (hp z y) (mul_nonneg (hK.r_nonneg z y) (hg0 z y)))
  have hk2s : ∀ z y, c z * (c y * D z y * (r z y * g z y)) =
      c y * (c z * D y z * (r y z * g y z)) :=
    fun z y => by rw [hK.D_symm z y, hgs z y, hK.r_symm z y]; ring
  have s2 := rowExpWeight_schur (c := c) (F := F) (G := F) hk20 hk2s hk2
  have s3 := rowExpWeight_schur (c := c) (F := F) (G := f) hk20 hk2s hk2
  -- the longer second step
  have n1 : ∀ y, ∑ z, c z * F z * (D z y * w y z) ≤ B := fun y => by
    have h1 : ∑ z, c z * (D y z * w y z) ^ 2 ≤ B := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) (hF y)
      simp only [hw]
      ring
    calc _ ≤ ∑ z, (c z * F z ^ 2 + c z * (D y z * w y z) ^ 2) / 2 := Finset.sum_le_sum fun z _ => by
          rw [hK.D_symm z y]
          nlinarith [mul_nonneg (hc z) (sq_nonneg (F z - D y z * w y z))]
      _ = ((∑ z, c z * F z ^ 2) + ∑ z, c z * (D y z * w y z) ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ B := by linarith
  have n2 : ∀ y, ∑ z, c z * F z * D z y ≤ (B + CJ) / 2 := fun y => by
    calc _ ≤ ∑ z, (c z * F z ^ 2 + c z * D y z ^ 2) / 2 := Finset.sum_le_sum fun z _ => by
          rw [hK.D_symm z y]
          nlinarith [mul_nonneg (hc z) (sq_nonneg (F z - D y z))]
      _ = ((∑ z, c z * F z ^ 2) + ∑ z, c z * D y z ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ _ := by linarith [hJ y]
  have s4 : ∑ y, ∑ z, c z * F z * (c y * D z y * f y) *
        (g x y * (w y z + κ * r x y * (1 + w y z))) ≤
      3 * B + κ * (K₀ + 2) * ((B + CJ) / 2 + B) := by
    calc _ = ∑ y, c y * D x y * (g x y * (∑ z, c z * F z * (D z y * w y z)) +
          κ * (r x y * g x y) * ((∑ z, c z * F z * D z y) + ∑ z, c z * F z * (D z y * w y z))) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by simp only [hf]; ring
      _ ≤ ∑ y, c y * D x y * (g x y * B + κ * (r x y * g x y) * ((B + CJ) / 2 + B)) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hp x y)
          · exact mul_le_mul_of_nonneg_left (n1 y) (hg0 x y)
          · exact mul_le_mul_of_nonneg_left (add_le_add (n2 y) (n1 y))
              (mul_nonneg hκ0 (mul_nonneg (hK.r_nonneg x y) (hg0 x y)))
      _ = B * (∑ y, c y * D x y * g x y) +
          κ * ((B + CJ) / 2 + B) * ∑ y, c y * D x y * (r x y * g x y) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ B * 3 + κ * ((B + CJ) / 2 + B) * (K₀ + 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (m1 x) (by linarith))
            (mul_le_mul_of_nonneg_left (m2 x) (mul_nonneg hκ0 (by linarith)))
      _ = _ := by ring
  calc _ = ∑ z, ∑ y, c z * F z * (c y * D z y * f y) * w x z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hFdef, hw, hf]
        ring
    _ ≤ ∑ z, ∑ y, c z * F z * (c y * D z y * f y) *
          (g y z * (w x y + κ * r y z * (1 + w x y)) + g x y * (w y z + κ * r x y * (1 + w y z))) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (rowExpWeight_rowWt_two hK hb0 hb1 hσ hτ0 hτ1 ha x y z)
          (mul_nonneg (mul_nonneg (hc z) (hF0 z)) (mul_nonneg (hp z y) (hD x y)))
    _ = (∑ z, ∑ y, c z * (c y * D z y * g z y) * (F z * F y)) +
          κ * ((∑ z, ∑ y, c z * (c y * D z y * (r z y * g z y)) * (F z * f y)) +
            ∑ z, ∑ y, c z * (c y * D z y * (r z y * g z y)) * (F z * F y)) +
          ∑ y, ∑ z, c z * F z * (c y * D z y * f y) *
            (g x y * (w y z + κ * r x y * (1 + w y z))) := by
        rw [Finset.sum_comm (f := fun y z => c z * F z * (c y * D z y * f y) *
            (g x y * (w y z + κ * r x y * (1 + w y z))))]
        simp only [mul_add κ, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hgs y z, hK.r_symm y z]
        simp only [hFdef, hf]
        ring
    _ ≤ 3 * B + κ * ((K₀ + 2) * ((B + CJ) / 2) + (K₀ + 2) * B) +
          (3 * B + κ * (K₀ + 2) * ((B + CJ) / 2 + B)) := by
        refine add_le_add (add_le_add (by linarith) (mul_le_mul_of_nonneg_left ?_ hκ0)) s4
        have t1 : (K₀ + 2) / 2 * ((∑ z, c z * F z ^ 2) + ∑ z, c z * f z ^ 2) ≤
            (K₀ + 2) / 2 * (B + CJ) :=
          mul_le_mul_of_nonneg_left (add_le_add hFB hfJ) (by linarith)
        have t2 : (K₀ + 2) / 2 * ((∑ z, c z * F z ^ 2) + ∑ z, c z * F z ^ 2) ≤
            (K₀ + 2) / 2 * (B + B) :=
          mul_le_mul_of_nonneg_left (add_le_add hFB hFB) (by linarith)
        linarith
    _ = 6 * B + κ * (K₀ + 2) * (3 * B + CJ) := by ring
    _ ≤ 8 * B := by
        have t0 : 0 ≤ κ * (K₀ + 2) := by positivity
        have t1 : 3 * B + CJ ≤ 2 * (2 + CJ) * B := by nlinarith
        have t2 := mul_le_mul_of_nonneg_left t1 t0
        have t3 := mul_le_mul_of_nonneg_right hδ (by linarith : 0 ≤ 2 * B)
        nlinarith

end Kernel

/-! ### Interpolation between no weight and the weight `h` -/

section Interp

/-- Hölder for a geometric mean: `Σ a^{1−θ}b^θ ≤ (Σa)^{1−θ}(Σb)^θ`, `0 < θ < 1`. -/
theorem rowExpWeight_holder_sum {ι : Type*} (S : Finset ι) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ S, a i ^ (1 - θ) * b i ^ θ ≤ (∑ i ∈ S, a i) ^ (1 - θ) * (∑ i ∈ S, b i) ^ θ := by
  have h1' : 0 < 1 - θ := by linarith
  have hpq : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div h1').2 (by linarith), ?_⟩
    rw [one_div, one_div, inv_inv, inv_inv]
    ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S hpq
    (f := fun i => a i ^ (1 - θ)) (g := fun i => b i ^ θ)
    (fun i _ => Real.rpow_nonneg (ha i) _) (fun i _ => Real.rpow_nonneg (hb i) _)
  have ea : ∀ i, (a i ^ (1 - θ)) ^ (1 / (1 - θ)) = a i := fun i => by
    rw [← Real.rpow_mul (ha i), mul_one_div_cancel h1'.ne', Real.rpow_one]
  have eb : ∀ i, (b i ^ θ) ^ (1 / θ) = b i := fun i => by
    rw [← Real.rpow_mul (hb i), mul_one_div_cancel h0.ne', Real.rpow_one]
  simpa only [ea, eb, one_div_one_div] using h

/-- `‖x‖_{p,c} ≥ 0`. -/
private theorem rowExpWeight_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The interpolation of a weighted norm (§14.5): if `w ≤ C h^θ` then
`‖w g‖_{p,c} ≤ C‖g‖_{p,c}^{1−θ}‖h g‖_{p,c}^θ`. -/
theorem rowExpWeight_wNorm_interp {p θ C : ℝ} (hp : 0 < p) (h0 : 0 < θ) (h1 : θ < 1) (hC : 0 ≤ C)
    {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {w h : Site l → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hh : ∀ x, 0 ≤ h x) (hwh : ∀ x, w x ≤ C * h x ^ θ) (g : Site l → ℂ) :
    wNorm p c (fun x => (w x : ℂ) * g x) ≤
      C * (wNorm p c g ^ (1 - θ) * wNorm p c (fun x => (h x : ℂ) * g x) ^ θ) := by
  have h1' : 0 < 1 - θ := by linarith
  have hsplit : ∀ X : ℝ, 0 ≤ X → X ^ (1 - θ) * X ^ θ = X := fun X hX => by
    rw [← Real.rpow_add' hX (by simp), sub_add_cancel, Real.rpow_one]
  set a : Site l → ℝ := fun x => c x ^ (1 - p / 2) * ‖g x‖ ^ p with ha
  set b : Site l → ℝ := fun x => c x ^ (1 - p / 2) * ‖(h x : ℂ) * g x‖ ^ p with hb
  have ha0 : ∀ x, 0 ≤ a x := fun x => mul_nonneg (Real.rpow_nonneg (hc x).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hb0 : ∀ x, 0 ≤ b x := fun x => mul_nonneg (Real.rpow_nonneg (hc x).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hpt : ∀ x, c x ^ (1 - p / 2) * ‖(w x : ℂ) * g x‖ ^ p ≤
      C ^ p * (a x ^ (1 - θ) * b x ^ θ) := by
    intro x
    have hcx : 0 ≤ c x ^ (1 - p / 2) := Real.rpow_nonneg (hc x).le _
    have hg := norm_nonneg (g x)
    have e1 : ‖(w x : ℂ) * g x‖ = w x * ‖g x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x)]
    have e2 : ‖(h x : ℂ) * g x‖ = h x * ‖g x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hh x)]
    have e3 : w x * ‖g x‖ ≤ C * (‖g x‖ ^ (1 - θ) * (h x * ‖g x‖) ^ θ) := by
      rw [Real.mul_rpow (hh x) hg]
      calc w x * ‖g x‖ ≤ C * h x ^ θ * ‖g x‖ := mul_le_mul_of_nonneg_right (hwh x) hg
        _ = C * h x ^ θ * (‖g x‖ ^ (1 - θ) * ‖g x‖ ^ θ) := by rw [hsplit _ hg]
        _ = _ := by ring
    have hhg : 0 ≤ h x * ‖g x‖ := mul_nonneg (hh x) hg
    have e4 : a x ^ (1 - θ) * b x ^ θ =
        c x ^ (1 - p / 2) * (‖g x‖ ^ (1 - θ) * (h x * ‖g x‖) ^ θ) ^ p := by
      simp only [ha, hb, e2]
      rw [Real.mul_rpow hcx (Real.rpow_nonneg hg _), Real.mul_rpow hcx (Real.rpow_nonneg hhg _),
        Real.mul_rpow (Real.rpow_nonneg hg _) (Real.rpow_nonneg hhg _), ← Real.rpow_mul hg,
        ← Real.rpow_mul hhg, ← Real.rpow_mul hg, ← Real.rpow_mul hhg, mul_comm p, mul_comm p]
      calc _ = (c x ^ (1 - p / 2)) ^ (1 - θ) * (c x ^ (1 - p / 2)) ^ θ *
            (‖g x‖ ^ ((1 - θ) * p) * (h x * ‖g x‖) ^ (θ * p)) := by ring
        _ = _ := by rw [hsplit _ hcx]
    rw [e4, e1]
    calc c x ^ (1 - p / 2) * (w x * ‖g x‖) ^ p
        ≤ c x ^ (1 - p / 2) * (C * (‖g x‖ ^ (1 - θ) * (h x * ‖g x‖) ^ θ)) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (hw x) hg) e3 hp.le) hcx
      _ = _ := by
          rw [Real.mul_rpow hC (mul_nonneg (Real.rpow_nonneg hg _) (Real.rpow_nonneg hhg _))]
          ring
  have hsa : 0 ≤ ∑ x, a x := Finset.sum_nonneg fun x _ => ha0 x
  have hsb : 0 ≤ ∑ x, b x := Finset.sum_nonneg fun x _ => hb0 x
  have hsum : ∑ x, c x ^ (1 - p / 2) * ‖(w x : ℂ) * g x‖ ^ p ≤
      C ^ p * ((∑ x, a x) ^ (1 - θ) * (∑ x, b x) ^ θ) := by
    refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rowExpWeight_holder_sum _ h0 h1 ha0 hb0)
      (Real.rpow_nonneg hC _)
  have hp' : 0 ≤ 1 / p := by positivity
  calc wNorm p c (fun x => (w x : ℂ) * g x)
      ≤ (C ^ p * ((∑ x, a x) ^ (1 - θ) * (∑ x, b x) ^ θ)) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _)
          (Real.rpow_nonneg (norm_nonneg _) _)) hsum hp'
    _ = C * (((∑ x, a x) ^ (1 / p)) ^ (1 - θ) * ((∑ x, b x) ^ (1 / p)) ^ θ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hC _)
          (mul_nonneg (Real.rpow_nonneg hsa _) (Real.rpow_nonneg hsb _)),
          Real.mul_rpow (Real.rpow_nonneg hsa _) (Real.rpow_nonneg hsb _), ← Real.rpow_mul hC,
          mul_one_div_cancel hp.ne', Real.rpow_one, ← Real.rpow_mul hsa, ← Real.rpow_mul hsb,
          ← Real.rpow_mul hsa, ← Real.rpow_mul hsb, mul_comm (1 / p), mul_comm (1 / p)]
    _ = _ := rfl

/-- `(AX)^{1−θ}(AY)^θ = A X^{1−θ}Y^θ`. -/
private theorem rowExpWeight_scale {A X Y θ : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (A * X) ^ (1 - θ) * (A * Y) ^ θ = A * (X ^ (1 - θ) * Y ^ θ) := by
  rw [Real.mul_rpow hA hX, Real.mul_rpow hA hY]
  calc _ = A ^ (1 - θ) * A ^ θ * (X ^ (1 - θ) * Y ^ θ) := by ring
    _ = _ := by rw [← Real.rpow_add' hA (by simp), sub_add_cancel, Real.rpow_one]

variable {d : RespData l} {q : ℕ} {θ C T : ℝ} {w h : Site l → ℝ}

/-- The interpolation of the drift error `E_b` of (8.3) [eq-A11-11-428] (§14.5): if `w ≤ C h^θ` then
`E_w ≤ C E_1^{1−θ}E_h^θ`. -/
theorem rowExpWeight_colE_interp (hc : ∀ x, 0 < d.mass x) (hq : 0 < q) (h0 : 0 < θ) (h1 : θ < 1)
    (hC : 0 ≤ C) (hT : 0 < T) (hw : ∀ x, 0 ≤ w x) (hh : ∀ x, 0 ≤ h x)
    (hwh : ∀ x, w x ≤ C * h x ^ θ) (a : Site l) :
    colE d q w a T ≤ C * (colE d q (fun _ => 1) a T ^ (1 - θ) * colE d q h a T ^ θ) := by
  have hp : (0 : ℝ) < 2 * q := by positivity
  have hN := rowExpWeight_wNorm_nonneg (2 * q) hc
  have hI := fun g => rowExpWeight_wNorm_interp hp h0 h1 hC hc hw hh hwh g
  set A : (Site l → ℝ) → ℝ := fun b =>
    wNorm (2 * q) d.mass (fun x => (b x : ℂ) * (d.C *ᵥ (d.Vc *ᵥ colZ d a)) x) with hA
  set s : (Site l → ℝ) → Site l → ℝ := fun b j =>
    wNorm (2 * q) d.mass (fun x => (b x : ℂ) * (d.C *ᵥ fun y => d.u j y * colZ d a y) x) with hs
  have hone : ∀ g : Site l → ℂ, (fun x => (((fun _ : Site l => (1 : ℝ)) x : ℝ) : ℂ) * g x) = g :=
    fun g => by funext x; simp
  have hA0 : ∀ b, 0 ≤ A b := fun b => hN _
  have hs0 : ∀ b j, 0 ≤ s b j := fun b j => hN _
  have hA1 : A w ≤ C * (A (fun _ => 1) ^ (1 - θ) * A h ^ θ) := by
    simp only [hA, hone]
    exact hI _
  have hs1 : ∀ j, s w j ≤ C * (s (fun _ => 1) j ^ (1 - θ) * s h j ^ θ) := fun j => by
    simp only [hs, hone]
    exact hI _
  set S : (Site l → ℝ) → ℝ := fun b => Real.sqrt (∑ j, s b j ^ 2) with hS
  have hS0 : ∀ b, 0 ≤ S b := fun b => Real.sqrt_nonneg _
  have hsq : ∀ X e : ℝ, 0 ≤ X → (X ^ e) ^ 2 = (X ^ 2) ^ e := fun X e hX => by
    rw [← Real.rpow_mul_natCast hX, ← Real.rpow_natCast_mul hX, mul_comm]
  have hsum0 : ∀ b, 0 ≤ ∑ j, s b j ^ 2 := fun b => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS1 : S w ≤ C * (S (fun _ => 1) ^ (1 - θ) * S h ^ θ) := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hC (mul_nonneg (Real.rpow_nonneg (hS0 _) _)
      (Real.rpow_nonneg (hS0 _) _)), ?_⟩
    calc ∑ j, s w j ^ 2 ≤ ∑ j, C ^ 2 * ((s (fun _ => 1) j ^ 2) ^ (1 - θ) * (s h j ^ 2) ^ θ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← hsq _ _ (hs0 _ _), ← hsq _ _ (hs0 _ _), ← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (hs0 _ _) (hs1 j) 2
      _ ≤ C ^ 2 * ((∑ j, s (fun _ => 1) j ^ 2) ^ (1 - θ) * (∑ j, s h j ^ 2) ^ θ) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (rowExpWeight_holder_sum _ h0 h1 (fun j => sq_nonneg _)
            fun j => sq_nonneg _) (sq_nonneg _)
      _ = _ := by
          rw [mul_pow, mul_pow, hsq _ _ (hS0 _), hsq _ _ (hS0 _), hS]
          simp only [Real.sq_sqrt (hsum0 _)]
  have hAS : A w + S w ≤ C * ((A (fun _ => 1) + S (fun _ => 1)) ^ (1 - θ) * (A h + S h) ^ θ) := by
    have h2 := rowExpWeight_holder_sum (Finset.univ : Finset Bool) h0 h1
      (a := fun i => cond i (A fun _ => 1) (S fun _ => 1)) (b := fun i => cond i (A h) (S h))
      (fun i => by cases i <;> simp [hA0, hS0]) (fun i => by cases i <;> simp [hA0, hS0])
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hC
    linarith
  have ht : 0 ≤ T ^ (-(1 / (2 * (q : ℝ)))) := Real.rpow_nonneg hT.le _
  have e : ∀ b, colE d q b a T = T ^ (-(1 / (2 * (q : ℝ)))) * (A b + S b) := fun b => rfl
  rw [e, e, e, rowExpWeight_scale ht (add_nonneg (hA0 _) (hS0 _)) (add_nonneg (hA0 _) (hS0 _))]
  have := mul_le_mul_of_nonneg_left hAS ht
  linarith

/-- The interpolation of the directional error `D_b` of (8.3) [eq-A11-11-428] (§14.5): if
`w ≤ C h^θ` then `D_w ≤ C D_1^{1−θ}D_h^θ`. -/
theorem rowExpWeight_colD_interp (hc : ∀ x, 0 < d.mass x) (hq : 0 < q) (h0 : 0 < θ) (h1 : θ < 1)
    (hC : 0 ≤ C) (hT : 0 < T) (hw : ∀ x, 0 ≤ w x) (hh : ∀ x, 0 ≤ h x)
    (hwh : ∀ x, w x ≤ C * h x ^ θ) (a : Site l) :
    colD d q w a T ≤ C * (colD d q (fun _ => 1) a T ^ (1 - θ) * colD d q h a T ^ θ) := by
  have hp : (0 : ℝ) < 2 * q := by positivity
  have hN := rowExpWeight_wNorm_nonneg (2 * q) hc
  have hI := fun g => rowExpWeight_wNorm_interp hp h0 h1 hC hc hw hh hwh g
  have h1' : 0 ≤ 1 - θ := by linarith
  set U := {θ : Site l → ℝ // ∑ j, θ j ^ 2 = 1} with hU
  set s : (Site l → ℝ) → U → ℝ := fun b η => wNorm (2 * q) d.mass (fun x => (b x : ℂ) *
      (d.C *ᵥ fun y => (∑ j, (η.val j : ℂ) * d.ξ j y) * colZ d a y) x) with hs
  have hs0 : ∀ b η, 0 ≤ s b η := fun b η => hN _
  have hbdd : ∀ b, BddAbove (Set.range (s b)) := fun b => col_bdd d hc hq b a
  have hone : ∀ g : Site l → ℂ, (fun x => (((fun _ : Site l => (1 : ℝ)) x : ℝ) : ℂ) * g x) = g :=
    fun g => by funext x; simp
  have hsup0 : ∀ b, 0 ≤ ⨆ η, s b η := fun b => Real.iSup_nonneg (hs0 b)
  have hsup : ⨆ η, s w η ≤ C * ((⨆ η, s (fun _ => 1) η) ^ (1 - θ) * (⨆ η, s h η) ^ θ) := by
    refine Real.iSup_le (fun η => ?_) (mul_nonneg hC (mul_nonneg (Real.rpow_nonneg (hsup0 _) _)
      (Real.rpow_nonneg (hsup0 _) _)))
    have h2 : s w η ≤ C * (s (fun _ => 1) η ^ (1 - θ) * s h η ^ θ) := by
      simp only [hs, hone]
      exact hI _
    refine h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.rpow_nonneg (hs0 _ _) _)
      (Real.rpow_nonneg (hsup0 _) _)) hC)
    · exact Real.rpow_le_rpow (hs0 _ _) (le_ciSup (hbdd _) η) h1'
    · exact Real.rpow_le_rpow (hs0 _ _) (le_ciSup (hbdd _) η) h0.le
  have ht : 0 ≤ T ^ (-(1 / (2 * (q : ℝ)))) := Real.rpow_nonneg hT.le _
  have e : ∀ b, colD d q b a T = T ^ (-(1 / (2 * (q : ℝ)))) * ⨆ η, s b η := fun b => rfl
  rw [e, e, e, rowExpWeight_scale ht (hsup0 _) (hsup0 _)]
  have := mul_le_mul_of_nonneg_left hsup ht
  linarith

/-- The exponent count of the interpolation (§14.5): `X ≤ K₁V^{−α}`, `Y ≤ K₂V^{β}` and
`0 ≤ θ ≤ 1` give `X^{1−θ}Y^θ ≤ K₁K₂V^{−(α − θ(α + β))}` for `K₁, K₂, V ≥ 1`. -/
theorem rowExpWeight_interp_exp {V α β θ K₁ K₂ X Y : ℝ} (hV : 0 < V) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hX : X ≤ K₁ * V ^ (-α))
    (hY : Y ≤ K₂ * V ^ β) :
    X ^ (1 - θ) * Y ^ θ ≤ K₁ * K₂ * V ^ (-(α - θ * (α + β))) := by
  have h1' : 0 ≤ 1 - θ := by linarith
  have hVn : ∀ e : ℝ, 0 ≤ V ^ e := fun e => Real.rpow_nonneg hV.le e
  have e1 : (K₁ * V ^ (-α)) ^ (1 - θ) ≤ K₁ * V ^ (-α * (1 - θ)) := by
    rw [Real.mul_rpow (by linarith) (hVn _), ← Real.rpow_mul hV.le]
    refine mul_le_mul_of_nonneg_right ?_ (hVn _)
    exact (Real.rpow_le_rpow_of_exponent_le hK₁ (by linarith)).trans_eq (Real.rpow_one _)
  have e2 : (K₂ * V ^ β) ^ θ ≤ K₂ * V ^ (β * θ) := by
    rw [Real.mul_rpow (by linarith) (hVn _), ← Real.rpow_mul hV.le]
    refine mul_le_mul_of_nonneg_right ?_ (hVn _)
    exact (Real.rpow_le_rpow_of_exponent_le hK₂ h1).trans_eq (Real.rpow_one _)
  calc _ ≤ K₁ * V ^ (-α * (1 - θ)) * (K₂ * V ^ (β * θ)) :=
        mul_le_mul ((Real.rpow_le_rpow hX0 hX h1').trans e1)
          ((Real.rpow_le_rpow hY0 hY h0).trans e2)
          (Real.rpow_nonneg hY0 _) (mul_nonneg (by linarith) (hVn _))
    _ = K₁ * K₂ * (V ^ (-α * (1 - θ)) * V ^ (β * θ)) := by ring
    _ = _ := by rw [← Real.rpow_add hV]; congr 2; ring

end Interp

/-! ### The bounds at a state -/

section State

variable {d : RespData l} {δ ζ b τ σ s K₀ CJ B R : ℝ} {n₀ : ℕ}

/-- `ρ_xz ≥ 0`. -/
private theorem rowExpWeight_rho_nonneg (d : RespData l) (x z : Site l) : 0 ≤ d.rho x z :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- `ρ_xz = ρ_zx`. -/
private theorem rowExpWeight_rho_comm (d : RespData l) (x z : Site l) : d.rho x z = d.rho z x := by
  rw [RespData.rho, RespData.rho, Return.transferSquares_torusDist_comm]

/-- The triangle inequality `ρ_xz ≤ ρ_xy + ρ_yz`. -/
private theorem rowExpWeight_rho_tri (d : RespData l) (x y z : Site l) :
    d.rho x z ≤ d.rho x y + d.rho y z := by
  have h : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
    exact_mod_cast Return.transferSquares_torusDist_triangle x y z
  rw [RespData.rho, RespData.rho, RespData.rho, ← add_mul]
  exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

/-- The kernel `𝒫` of a positive solution with the scaled distance `r = ρ/R` of (14.1) [wa:caps] is
a reversible Markov kernel with a length. -/
theorem rowExpWeight_ker (hd : RootState d) (hR : 0 < R) :
    RowExpWeight_Ker d.mass d.D (rDist d R) := by
  obtain ⟨hP0, hP1, hrev, -, hc, -, -⟩ := field_markov d hd
  refine ⟨fun x => (hc x).le, fun x z => ?_, fun x z => ?_, hP1, fun x z => ?_, fun x z => ?_,
    fun x y z => ?_⟩
  · exact nonneg_of_mul_nonneg_right (hP0 x z) (hc z)
  · have h := hrev x z
    simp only [RespData.P] at h
    have h2 : d.mass x * d.mass z * (d.D x z - d.D z x) = 0 := by linear_combination h
    have h3 := (mul_eq_zero.1 h2).resolve_left (mul_pos (hc x) (hc z)).ne'
    linarith
  · exact div_nonneg (rowExpWeight_rho_nonneg d x z) hR.le
  · rw [rDist, rDist, rowExpWeight_rho_comm]
  · rw [rDist, rDist, rDist, ← add_div]
    exact div_le_div_of_nonneg_right (rowExpWeight_rho_tri d x y z) hR.le

/-- `|C_xz|² = K c_x c_z D_xz`. -/
theorem rowExpWeight_normSq (hd : RootState d) (x z : Site l) :
    ‖d.C x z‖ ^ 2 = d.m * d.mass x * (d.mass z * d.D x z) := by
  have hc := (field_markov d hd).2.2.2.2.1
  have h1 := (hc x).ne'
  have h2 := (hc z).ne'
  have h3 := hd.2.1.ne'
  rw [RespData.D]
  field_simp

/-- `|z_y|² = c_yD_xy` for the normalized column `z = Ce_x/√(Kc_x)`. -/
private theorem rowExpWeight_colZ_sq (hd : RootState d) (x y : Site l) :
    ‖colZ d x y‖ ^ 2 = d.mass y * d.D x y := by
  have hc := (field_markov d hd).2.2.2.2.1
  have hm := hd.2.1
  have h1 := hc x
  rw [colZ, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_pos hm h1).le, rowExpWeight_normSq hd,
    (rowExpWeight_ker hd one_pos).D_symm y x]
  field_simp

/-- The row test of (14.11) [wa:high] in the form of the kernel. -/
private theorem rowExpWeight_row_form
    (hW : ∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) (x : Site l) :
    ∑ z, d.mass z * d.D x z * rowWt δ ζ b τ (rDist d R x z) ^ 2 ≤ 1 :=
  (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans_le (hW x)

/-- The displacement line (14.10) [wa:displacement] at `j = 1`: `E_x r^{400} ≤ K₀`. -/
theorem rowExpWeight_displ (hn : 1 ≤ n₀) (hV : DisplLine d R K₀ n₀ 1) (x : Site l) :
    ∑ z, d.mass z * d.D x z * rDist d R x z ^ (400 : ℕ) ≤ K₀ := by
  have h := hV 1 le_rfl hn x
  simpa [pKer, RespData.P] using h

/-- The column moment with the weight `w` at `q = 1` is the row test:
`‖[w]z‖² = Σ_z w(r_xz)²𝒫_xz`. -/
theorem rowExpWeight_colY_row (hd : RootState d) (w : Site l → ℝ) (x : Site l) :
    Warm.colY d 1 w x = ∑ z, w z ^ 2 * d.P x z := by
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_one, rowExpWeight_colZ_sq hd, Nat.cast_one, sub_self, Real.rpow_zero, one_mul]
  rfl

/-- The column moment with the weight `w` at `q = 2` is the fourth test:
`‖[w]z‖⁴_{4,c} = ∫ w(r_xz)⁴D_xz² dc_z`. -/
theorem rowExpWeight_colY_fourth (hd : RootState d) (w : Site l → ℝ) (x : Site l) :
    Warm.colY d 2 w x = ∑ z, d.mass z * w z ^ 4 * d.D x z ^ 2 := by
  refine Finset.sum_congr rfl fun z _ => ?_
  have hc := (field_markov d hd).2.2.2.2.1 z
  rw [show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one, pow_mul ‖colZ d x z‖,
    rowExpWeight_colZ_sq hd]
  field_simp
  ring

/-- The injection of (8.4) [eq-A11-11-429] for the row test (14.11) [wa:high] (§14.5): `𝓘 ≤ 8` at
`q = 1` with the weight `w(r_x·)`, if the row test holds at ratio one and
`C_{400}δζ(K₀ + 2) ≤ 1/2`. -/
theorem rowExpWeight_colI_row (hd : RootState d) (hR : 0 < R) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hb : (3 : ℝ) ^ b - 1 ≤ 1 / 4) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (ha : 0 ≤ δ * ζ)
    (hW : ∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) (hn : 1 ≤ n₀)
    (hV : DisplLine d R K₀ n₀ 1) (hδ : rowExpWeight_C * (δ * ζ) * (K₀ + 2) ≤ 1 / 2) (x : Site l) :
    colI d 1 (fun z => rowWt δ ζ b τ (rDist d R x z)) x ≤ 8 := by
  have hK := rowExpWeight_ker hd hR
  refine le_trans (le_of_eq ?_) (rowExpWeight_twoStep_row hK hb0 hb1 (rowExpWeight_sigma hb0.le).2
    hb hτ0 hτ1
    ha (rowExpWeight_row_form hW) (rowExpWeight_displ hn hV) hδ x)
  simp only [colI, Finset.mul_sum, RespData.P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [hK.D_symm z y, hK.D_symm y x]
  simp only [Nat.sub_self, pow_zero, mul_one]
  ring

/-- The injection of (8.4) [eq-A11-11-429] for the fourth test (14.12) [wa:decline] (§14.5):
`𝓘 ≤ 8B` at `q = 2` with the weight `w(r_x·)`, if the row test holds at ratio one, the fourth test
with the bound `B ≥ 1`, `J ≤ C_J` and `C_{400}δζ(K₀ + 2)(2 + C_J) ≤ 1`. -/
theorem rowExpWeight_colI_fourth (hd : RootState d) (hR : 0 < R) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hb : (3 : ℝ) ^ b - 1 ≤ 1 / 4) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (ha : 0 ≤ δ * ζ)
    (hW : ∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) (hn : 1 ≤ n₀)
    (hV : DisplLine d R K₀ n₀ 1) (hB : 1 ≤ B)
    (hF : ∀ x, ∑ z, d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2 ≤ B)
    (hJ : d.J 0 ≤ CJ) (hδ : rowExpWeight_C * (δ * ζ) * (K₀ + 2) * (2 + CJ) ≤ 1) (x : Site l) :
    colI d 2 (fun z => rowWt δ ζ b τ (rDist d R x z)) x ≤ 8 * B := by
  have hK := rowExpWeight_ker hd hR
  have hJ' : ∀ x, ∑ z, d.mass z * d.D x z ^ 2 ≤ CJ := fun x => by
    have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    refine le_trans ?_ hJ
    simpa only [RespData.J, mul_zero, pow_zero, mul_one] using h
  refine le_trans (le_of_eq ?_) (rowExpWeight_twoStep_fourth hK hb0 hb1
    (rowExpWeight_sigma hb0.le).2
    hb hτ0
    hτ1 ha (rowExpWeight_row_form hW) (rowExpWeight_displ hn hV) hB hF hJ' hδ x)
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hK.D_symm z x, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hK.D_symm y x, RespData.P]
  norm_num

/-- The internal noise square of `Z_h` (§14.5): the two-step sum
`Σ_xz h(r_xz)²Σ_j |C_xj|²|C_jz|²/(Kc_j)` is at most `6 Σ_xz h(r_xz)²|C_xz|²`. -/
theorem rowExpWeight_noise_high (hd : RootState d) (hR : 0 < R) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hb : (3 : ℝ) ^ b - 1 ≤ 1 / 4) (hbτ : (3 : ℝ) ^ b - 1 ≤ τ) (ha : 0 ≤ δ * ζ)
    (hW : ∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) :
    ∑ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 *
        ∑ j, ‖d.C x j‖ ^ 2 * ‖d.C j z‖ ^ 2 / (d.m * d.mass j) ≤
      6 * ∑ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2 := by
  have hc := (field_markov d hd).2.2.2.2.1
  have hm := hd.2.1
  have h := mul_le_mul_of_nonneg_left (rowExpWeight_twoStep_high (rowExpWeight_ker hd hR) hb0 hb1
    (rowExpWeight_sigma hb0.le).2 hbτ hb ha (rowExpWeight_row_form hW)) hm.le
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => ?_
    have := (hc j).ne'
    rw [rowExpWeight_normSq hd, rowExpWeight_normSq hd]
    field_simp
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [rowExpWeight_normSq hd]
    ring

/-- The weighted squared row lengths of `C` (§14.5): `Σ_z h(r_xz)^s|C_xz|² ≤ 3Kc_x` for
`0 ≤ s ≤ min(2τ, 1/2)`; at `s = 2σ` these are the row lengths of the shells of (14.13)
[wa:shells]. -/
theorem rowExpWeight_rowLen (hd : RootState d) (hR : 0 < R) (hb0 : 0 ≤ b) (hs0 : 0 ≤ s)
    (hs : s ≤ 2 * τ) (hs1 : s ≤ 1 / 2) (ha : 0 ≤ δ * ζ)
    (hW : ∀ x, ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z ≤ 1) (x : Site l) :
    ∑ z, rowH δ ζ b (rDist d R x z) ^ s * ‖d.C x z‖ ^ 2 ≤ 3 * (d.m * d.mass x) := by
  have hc := (field_markov d hd).2.2.2.2.1
  have h := mul_le_mul_of_nonneg_left (rowExpWeight_moment_three (rowExpWeight_ker hd hR) hb0 hs0
    hs hs1 ha
    (rowExpWeight_row_form hW) x) (mul_pos hd.2.1 (hc x)).le
  rw [mul_comm 3]
  refine le_trans (le_of_eq ?_) h
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [rowExpWeight_normSq hd]
  ring

end State

/-! ### The decline of the weights along a stage -/

section Decline

variable {δ b τ : ℝ}

/-- The ramp grows at logarithmic rate at most `1/16`. -/
theorem rowExpWeight_zeta_le {ζm sF s t : ℝ} (hst : s ≤ t) :
    zetaRamp ζm sF t ≤ Real.exp ((t - s) / 16) * zetaRamp ζm sF s := by
  have hE : 1 ≤ Real.exp ((t - s) / 16) := Real.one_le_exp (by linarith)
  have e : ζm * Real.exp ((t - sF) / 16) =
      Real.exp ((t - s) / 16) * (ζm * Real.exp ((s - sF) / 16)) := by
    rw [show (t - sF) / 16 = (t - s) / 16 + (s - sF) / 16 by ring, Real.exp_add]
    ring
  unfold zetaRamp
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← e]
  exact min_le_min hE le_rfl

/-- The length factor declines at logarithmic rate at most `1/4`. -/
theorem rowExpWeight_capLen_le {𝔟 s₀ s t : ℝ} (hst : s ≤ t) :
    Real.exp (-((t - s) / 4)) * capLen 𝔟 s₀ s ≤ capLen 𝔟 s₀ t := by
  have hE : Real.exp (-((t - s) / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e : 𝔟 ^ dExp * Real.exp (-(t - s₀) / 4) =
      Real.exp (-((t - s) / 4)) * (𝔟 ^ dExp * Real.exp (-(s - s₀) / 4)) := by
    rw [show -(t - s₀) / 4 = -((t - s) / 4) + -(s - s₀) / 4 by ring, Real.exp_add]
    ring
  unfold capLen
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← e]
  exact max_le_max hE le_rfl

/-- The logarithmic decline of `δζr` on a stage is at least `3/16` (§14.5): between two times
`s ≤ t` with `h_t = e^{−(t−s)}h_s`,
`δζ(t)r_t(x,z) ≤ e^{−3(t−s)/16}δζ(s)r_s(x,z)`. -/
theorem rowExpWeight_decline {d d' : RespData l} {ζm sF 𝔟 s₀ s t : ℝ} (hδ : 0 ≤ δ) (hζ : 0 ≤ ζm)
    (hst : s ≤ t) (hh : d'.h = Real.exp (-(t - s)) * d.h) (x z : Site l) :
    δ * zetaRamp ζm sF t * rDist d' (capLen 𝔟 s₀ t) x z ≤
      Real.exp (-(3 / 16 * (t - s))) *
        (δ * zetaRamp ζm sF s * rDist d (capLen 𝔟 s₀ s) x z) := by
  have hR : 0 < capLen 𝔟 s₀ s := zero_lt_one.trans_le (le_max_left _ _)
  have hR' : 0 < capLen 𝔟 s₀ t := zero_lt_one.trans_le (le_max_left _ _)
  have hz := rowExpWeight_zeta_le (ζm := ζm) (sF := sF) hst
  have hz0 : 0 ≤ zetaRamp ζm sF t := le_min zero_le_one (mul_nonneg hζ (Real.exp_pos _).le)
  have hz0' : 0 ≤ zetaRamp ζm sF s := le_min zero_le_one (mul_nonneg hζ (Real.exp_pos _).le)
  have hr0 := rowExpWeight_rho_nonneg d x z
  have hsq : Real.sqrt (Real.exp (-(t - s))) = Real.exp (-((t - s) / 2)) := by
    rw [show -(t - s) = -((t - s) / 2) + -((t - s) / 2) by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hρ : d'.rho x z = Real.exp (-((t - s) / 2)) * d.rho x z := by
    unfold RespData.rho
    rw [hh, Real.sqrt_mul (Real.exp_pos _).le, hsq]
    ring
  have hr : rDist d' (capLen 𝔟 s₀ t) x z ≤
      Real.exp (-((t - s) / 4)) * rDist d (capLen 𝔟 s₀ s) x z := by
    unfold rDist
    rw [hρ, ← mul_div_assoc, div_le_div_iff₀ hR' hR]
    have h1 := mul_le_mul_of_nonneg_left (rowExpWeight_capLen_le (𝔟 := 𝔟) (s₀ := s₀) hst)
      (mul_nonneg (Real.exp_pos (-((t - s) / 4))).le hr0)
    have h2 : Real.exp (-((t - s) / 2)) =
        Real.exp (-((t - s) / 4)) * Real.exp (-((t - s) / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    linarith
  have hrd0 : 0 ≤ rDist d' (capLen 𝔟 s₀ t) x z :=
    div_nonneg (rowExpWeight_rho_nonneg d' x z) hR'.le
  have hE : Real.exp (-(3 / 16 * (t - s))) =
      Real.exp ((t - s) / 16) * Real.exp (-((t - s) / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ = δ * (zetaRamp ζm sF t * rDist d' (capLen 𝔟 s₀ t) x z) := by ring
    _ ≤ δ * (Real.exp ((t - s) / 16) * zetaRamp ζm sF s *
          (Real.exp (-((t - s) / 4)) * rDist d (capLen 𝔟 s₀ s) x z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hz hr hrd0
          (mul_nonneg (Real.exp_pos _).le hz0')) hδ
    _ = _ := by rw [hE]; ring

/-- The derivative of `−κ(t − s)`. -/
private theorem rowExpWeight_line (κ s t : ℝ) : HasDerivAt (fun t => -(κ * (t - s))) (-κ) t := by
  have h := ((hasDerivAt_id t).sub_const s).const_mul (-κ)
  simpa [neg_mul] using h

/-- The weight along the smooth decline `u e^{−κ(t−s)}` of the scaled length, with
`∂_t w^{2q} ≤ −800qκ w^{2q}` (§14.5): at `κ = 3/16` the rates are `150` at `q = 1` and `300` at
`q = 2`. -/
theorem rowExpWeight_decay_wt {ζ κ r : ℝ} (hτ : 0 ≤ τ) (hb : 0 ≤ b) (hκ : 0 ≤ κ) (ha : 0 ≤ δ * ζ)
    (hr : 0 ≤ r) {q : ℕ} (hq : 1 ≤ q) (s t : ℝ) :
    ∃ D : ℝ, HasDerivAt (fun t => rowWt δ ζ b τ (r * Real.exp (-(κ * (t - s)))) ^ (2 * q)) D t ∧
      D ≤ -(800 * q * κ) * rowWt δ ζ b τ (r * Real.exp (-(κ * (t - s)))) ^ (2 * q) := by
  rcases (mul_nonneg ha hr).eq_or_lt with hu | hu
  · have h0 : ∀ t, rowWt δ ζ b τ (r * Real.exp (-(κ * (t - s)))) ^ (2 * q) = 0 := fun t => by
      rw [rowWt, ← mul_assoc, ← hu, zero_mul, zero_pow (by norm_num), zero_mul,
        zero_pow (by omega)]
    simp only [h0]
    exact ⟨0, hasDerivAt_const _ _, by simp⟩
  · set u : ℝ → ℝ := fun t => δ * ζ * (r * Real.exp (-(κ * (t - s)))) with hudef
    have hu0 : ∀ t, 0 < u t := fun t => by
      simp only [hudef, ← mul_assoc]
      exact mul_pos hu (Real.exp_pos _)
    have hu' : HasDerivAt u (-κ * u t) t := by
      have h2 := ((rowExpWeight_line κ s t).exp.const_mul r).const_mul (δ * ζ)
      refine h2.congr_deriv ?_
      simp only [hudef]
      ring
    have hb' : HasDerivAt (fun t => u t ^ b) (-κ * b * u t ^ b) t := by
      refine (hu'.rpow_const (p := b) (Or.inl (hu0 t).ne')).congr_deriv ?_
      rw [Real.rpow_sub_one (hu0 t).ne']
      have := (hu0 t).ne'
      field_simp
    have hform : ∀ t, rowWt δ ζ b τ (r * Real.exp (-(κ * (t - s)))) ^ (2 * q) =
        u t ^ (800 * q) * Real.exp (2 * q * τ * u t ^ b) := fun t => by
      rw [rowWt, rowExpWeight_rowH_rpow, mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
      congr 1
      · congr 1; ring
      · congr 1; push_cast; ring
    have hder := (hu'.pow (800 * q)).mul ((hb'.const_mul (2 * q * τ)).exp)
    refine ⟨-(κ * (800 * q + 2 * q * τ * b * u t ^ b)) *
      (u t ^ (800 * q) * Real.exp (2 * q * τ * u t ^ b)), ?_, ?_⟩
    · refine (hder.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall hform)
      have e : u t ^ (800 * q) = u t ^ (800 * q - 1) * u t := by
        rw [← pow_succ]; congr 1; omega
      simp only [Pi.pow_apply, e]
      push_cast
      ring
    · rw [hform t]
      have h1 : 0 ≤ u t ^ (800 * q) * Real.exp (2 * q * τ * u t ^ b) :=
        mul_nonneg (pow_nonneg (hu0 t).le _) (Real.exp_pos _).le
      have h2 : 0 ≤ κ * (2 * q * τ * b * u t ^ b) := by
        have := (Real.rpow_nonneg (hu0 t).le b)
        positivity
      nlinarith [mul_nonneg h2 h1]

/-- The weight `h²` along the smooth decline of the scaled length (§14.5):
`∂_t h² = −2κb log h · h²`; at `κ = 3/16` the factor is `(3b/8)log h`. -/
theorem rowExpWeight_decay_h {ζ κ r : ℝ} (hb : 0 < b) (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r) (s t : ℝ) :
    HasDerivAt (fun t => rowH δ ζ b (r * Real.exp (-(κ * (t - s)))) ^ 2)
      (-(2 * κ * b * Real.log (rowH δ ζ b (r * Real.exp (-(κ * (t - s)))))) *
        rowH δ ζ b (r * Real.exp (-(κ * (t - s)))) ^ 2) t := by
  rcases (mul_nonneg ha hr).eq_or_lt with hu | hu
  · have h0 : ∀ t, rowH δ ζ b (r * Real.exp (-(κ * (t - s)))) = 1 := fun t => by
      rw [rowH, ← mul_assoc, ← hu, zero_mul, Real.zero_rpow hb.ne', Real.exp_zero]
    simp only [h0]
    simpa using hasDerivAt_const t (1 : ℝ)
  · set u : ℝ → ℝ := fun t => δ * ζ * (r * Real.exp (-(κ * (t - s)))) with hudef
    have hu0 : ∀ t, 0 < u t := fun t => by
      simp only [hudef, ← mul_assoc]
      exact mul_pos hu (Real.exp_pos _)
    have hu' : HasDerivAt u (-κ * u t) t := by
      have h2 := ((rowExpWeight_line κ s t).exp.const_mul r).const_mul (δ * ζ)
      refine h2.congr_deriv ?_
      simp only [hudef]
      ring
    have hb' : HasDerivAt (fun t => u t ^ b) (-κ * b * u t ^ b) t := by
      refine (hu'.rpow_const (p := b) (Or.inl (hu0 t).ne')).congr_deriv ?_
      rw [Real.rpow_sub_one (hu0 t).ne']
      have := (hu0 t).ne'
      field_simp
    have hder := hb'.exp.pow 2
    rw [rowExpWeight_log_rowH]
    refine (hder.congr_deriv ?_)
    simp only [rowH, hudef]
    push_cast
    ring

/-- The weight at the later time is at most the smoothly declined weight of the earlier time. -/
theorem rowExpWeight_wt_step {d d' : RespData l} {ζm sF 𝔟 s₀ s t : ℝ} (hτ : 0 ≤ τ) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (hζ : 0 ≤ ζm) (hst : s ≤ t)
    (hh : d'.h = Real.exp (-(t - s)) * d.h) (x z : Site l) :
    rowWt δ (zetaRamp ζm sF t) b τ (rDist d' (capLen 𝔟 s₀ t) x z) ≤
        rowWt δ (zetaRamp ζm sF s) b τ
          (rDist d (capLen 𝔟 s₀ s) x z * Real.exp (-(3 / 16 * (t - s)))) ∧
      rowH δ (zetaRamp ζm sF t) b (rDist d' (capLen 𝔟 s₀ t) x z) ≤
        rowH δ (zetaRamp ζm sF s) b
          (rDist d (capLen 𝔟 s₀ s) x z * Real.exp (-(3 / 16 * (t - s)))) := by
  have hz : 0 ≤ zetaRamp ζm sF t := le_min zero_le_one (mul_nonneg hζ (Real.exp_pos _).le)
  have h0 : 0 ≤ δ * zetaRamp ζm sF t * rDist d' (capLen 𝔟 s₀ t) x z :=
    mul_nonneg (mul_nonneg hδ hz) (div_nonneg (rowExpWeight_rho_nonneg d' x z)
      (zero_le_one.trans (le_max_left _ _)))
  have h1 := (rowExpWeight_decline (sF := sF) (s₀ := s₀) hδ hζ hst hh x z).trans_eq
    (show _ = δ * zetaRamp ζm sF s *
      (rDist d (capLen 𝔟 s₀ s) x z * Real.exp (-(3 / 16 * (t - s)))) by ring)
  exact ⟨rowExpWeight_rowWt_le hb hτ h0 h1, rowExpWeight_rowH_le hb h0 h1⟩

end Decline

end Anderson2D.Stage
