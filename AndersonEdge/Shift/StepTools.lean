module

public import AndersonEdge.Removal.EarlyRemoval
public import AndersonEdge.Removal.TileInputs
public import AndersonEdge.Shift.LateTile
public import AndersonEdge.Shift.Side

/-!
# Scalar bounds for the applications

Comparisons of powers and exponentials, and the combination of the three replacements of §64.2.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

noncomputable section

namespace AndersonEdge.StepT

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

/-- A lower power of `t` is at most a small multiple of a higher one. -/
theorem ev_rpow {a b : ℝ} (hab : a < b) (K c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, K * t ^ a ≤ c * t ^ b := by
  have h := tendsto_rpow_atTop (show 0 < b - a by linarith)
  filter_upwards [h.eventually_ge_atTop (|K| / c), eventually_gt_atTop 0] with t ht h0
  rw [div_le_iff₀ hc] at ht
  have e : t ^ b = t ^ (b - a) * t ^ a := by rw [← Real.rpow_add h0]; ring_nf
  have h1 : 0 ≤ t ^ a := by positivity
  calc K * t ^ a ≤ |K| * t ^ a := by gcongr; exact le_abs_self K
    _ ≤ t ^ (b - a) * c * t ^ a := by gcongr
    _ = _ := by rw [e]; ring

/-- A constant is at most a small multiple of a positive power of `t`. -/
theorem ev_const {b : ℝ} (hb : 0 < b) (K c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, K ≤ c * t ^ b := by
  have h := ev_rpow hb K c hc
  simpa using h

/-- A logarithm is at most a small multiple of a positive power of `t`. -/
theorem ev_log {b : ℝ} (hb : 0 < b) (K c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, K * Real.log t ≤ c * t ^ b := by
  have h := (isLittleO_log_rpow_atTop hb).bound (show 0 < c / (|K| + 1) by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with t ht h0
  have h1 : 0 ≤ Real.log t := Real.log_nonneg h0
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (by positivity)] at ht
  calc K * Real.log t ≤ (|K| + 1) * Real.log t := by gcongr; linarith [le_abs_self K]
    _ ≤ (|K| + 1) * (c / (|K| + 1) * t ^ b) := by gcongr
    _ = _ := by field_simp

/-- Every exponential of a lower power times a power of `t` is beaten by `e^{-c t^b}`. -/
theorem ev_small {a b : ℝ} (hab : a < b) (hb : 0 < b) (K₀ K c n : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, K₀ * t ^ n * Real.exp (K * t ^ a) * Real.exp (-(c * t ^ b)) ≤
      t ^ (-500 : ℝ) := by
  filter_upwards [ev_rpow hab K (c / 3) (by positivity),
    ev_log hb (n + 500) (c / 3) (by positivity),
    ev_const hb (Real.log (|K₀| + 1)) (c / 3) (by positivity), eventually_gt_atTop 0]
    with t h1 h2 h3 h0
  have e1 : ∀ s : ℝ, t ^ s = Real.exp (s * Real.log t) := fun s => by
    rw [Real.rpow_def_of_pos h0, mul_comm]
  have e2 : K₀ ≤ Real.exp (Real.log (|K₀| + 1)) := by
    rw [Real.exp_log (by positivity)]; linarith [le_abs_self K₀]
  calc K₀ * t ^ n * Real.exp (K * t ^ a) * Real.exp (-(c * t ^ b))
      ≤ Real.exp (Real.log (|K₀| + 1)) * t ^ n * Real.exp (K * t ^ a) *
        Real.exp (-(c * t ^ b)) := by gcongr
    _ = Real.exp (Real.log (|K₀| + 1) + n * Real.log t + K * t ^ a + -(c * t ^ b)) := by
        rw [e1 n, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((-500 : ℝ) * Real.log t) := Real.exp_le_exp.2 (by linarith)
    _ = _ := (e1 _).symm

/-- `e^x ≤ 100 ⌈e^x/100⌉ ≤ 2 e^x` for `x ≥ 5`. -/
theorem recTiles_range {κ : ℝ} (h : 5 ≤ κ ^ (91 / 100 : ℝ)) :
    Real.exp (κ ^ (91 / 100 : ℝ)) ≤ ((100 * recTiles κ : ℕ) : ℝ) ∧
      ((100 * recTiles κ : ℕ) : ℝ) ≤ 2 * Real.exp (κ ^ (91 / 100 : ℝ)) := by
  set x := κ ^ (91 / 100 : ℝ)
  have h1 := Nat.le_ceil (Real.exp x / 100)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ Real.exp x / 100 by positivity)
  have h3 : (100 : ℝ) ≤ Real.exp x := by
    have h4 : Real.exp 5 ≤ Real.exp x := Real.exp_le_exp.2 h
    have h5 : (100 : ℝ) ≤ Real.exp 5 := by
      have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [this]
      calc (100 : ℝ) ≤ 2.7 ^ 5 := by norm_num
        _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]
    linarith
  have h6 : (recTiles κ : ℝ) = (⌈Real.exp x / 100⌉₊ : ℝ) := rfl
  push_cast
  rw [h6]
  constructor <;> linarith

/-- The inverse mesh is between `e^{Ak}` and `2e^{Ak}`. -/
theorem meshInv_range {A k : ℝ} (h : 0 ≤ A * k) :
    Real.exp (A * k) ≤ meshInv A k ∧ (meshInv A k : ℝ) ≤ 2 * Real.exp (A * k) := by
  have h2 := Nat.ceil_lt_add_one (Real.exp_pos (A * k)).le
  exact ⟨Nat.le_ceil _, by unfold meshInv; linarith [Real.one_le_exp h]⟩

/-- The error of the three replacements of §64.2 [ss:recursion:2] at one level, with the constants
of (62.3) [disp:point-bridge:3], of the removal and of (63.3) [disp:localize:3]. -/
theorem step_combine {X L M B C₁ C₂ C₃ θ a e r₁ r₂ η w : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hL : 0 ≤ L)
    (h1 : X ≤ a * L + C₁ * w) (h2 : L ≤ e * (M + r₁) + C₂ * r₂) (h3 : M ≤ B + C₃ * η)
    (ha : a ≤ 1 + θ) (he : e ≤ 1 + θ) (he0 : 0 ≤ e) (hr₁ : r₁ ≤ θ) (hr₂ : C₂ * r₂ ≤ θ)
    (hη : η ≤ 3 * θ) (hw : w ≤ θ) :
    X ≤ (1 + (9 + 12 * C₃ + C₁) * θ) * B + (9 + 12 * C₃ + C₁) * θ := by
  have g1 : M + r₁ ≤ B + (3 * C₃ + 1) * θ := by nlinarith
  have g2 : L ≤ (1 + θ) * (B + (3 * C₃ + 1) * θ) + θ := by
    have h5 : 0 ≤ B + (3 * C₃ + 1) * θ := by positivity
    calc L ≤ e * (M + r₁) + C₂ * r₂ := h2
      _ ≤ e * (B + (3 * C₃ + 1) * θ) + θ := by gcongr
      _ ≤ _ := by gcongr
  have g3 : X ≤ (1 + θ) * ((1 + θ) * (B + (3 * C₃ + 1) * θ) + θ) + C₁ * θ := by
    calc X ≤ a * L + C₁ * w := h1
      _ ≤ (1 + θ) * L + C₁ * θ := by gcongr
      _ ≤ _ := by gcongr
  have g4 : θ ^ 2 ≤ θ := by nlinarith
  have g5 : θ ^ 2 * B ≤ θ * B := by gcongr
  have g6 : θ ^ 3 ≤ θ := by nlinarith
  have g7 : 0 ≤ C₃ * θ := by positivity
  have g8 : C₃ * θ ^ 2 ≤ C₃ * θ := by gcongr
  have g9 : C₃ * θ ^ 3 ≤ C₃ * θ := by gcongr
  have g10 : 0 ≤ (C₃ * θ) * B := by positivity
  have g11 : 0 ≤ (C₁ * θ) * B := by positivity
  have g12 : 0 ≤ θ * B := by positivity
  nlinarith

/-- The fourth power of `1 + z` for small `z`. -/
theorem pow_four_le {z θ : ℝ} (h0 : 0 ≤ z) (h : 15 * z ≤ θ) (h1 : θ ≤ 1) :
    (1 + z) ^ 4 ≤ 1 + θ := by
  have hz1 : z ≤ 1 := by linarith
  have h2 : z ^ 2 ≤ z := by nlinarith
  have h3 : z ^ 3 ≤ z := by calc z ^ 3 = z ^ 2 * z := by ring
      _ ≤ z ^ 2 * 1 := by gcongr
      _ ≤ z := by linarith
  have h4 : z ^ 4 ≤ z := by calc z ^ 4 = z ^ 3 * z := by ring
      _ ≤ z ^ 3 * 1 := by gcongr
      _ ≤ z := by linarith
  calc (1 + z) ^ 4 = 1 + 4 * z + 6 * z ^ 2 + 4 * z ^ 3 + z ^ 4 := by ring
    _ ≤ _ := by linarith

/-- A product of two exponentials that is at most `1/4`. -/
theorem quarter_le {a b : ℝ} (h1 : b ≤ 1 / 2 * a) (h2 : 4 ≤ a) :
    Real.exp (-a) * Real.exp b ≤ 1 / 4 := by
  rw [← Real.exp_add]
  have h3 : Real.exp 2 * Real.exp (-a + b) ≤ 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_one_iff.2 (by linarith)
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]; nlinarith [Real.exp_one_gt_d9]
  nlinarith [Real.exp_pos (-a + b)]

/-- The logarithm of a number that is at most `2e^a`. -/
theorem log_two_exp {W a : ℝ} (h0 : 0 < W) (h : W ≤ 2 * Real.exp a) : Real.log W ≤ a + 1 := by
  have h := Real.log_le_log h0 h
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
  linarith [Real.log_two_lt_d9]

/-- A bound of a size by the square of a larger one. -/
theorem abs_le_sq {u x W : ℝ} (h : |u| ≤ x) (h1 : 0 ≤ x) (h2 : x ≤ W) : |u| ≤ (1 + W) ^ 2 := by
  nlinarith

/-- The cap `4e^{-t^{0.9}}` is below every fixed negative power of `t`. -/
theorem cut_le {t C₀ : ℝ} (ht : 10 ≤ t)
    (h : (|C₀| + 2) * Real.log t ≤ t ^ (9 / 10 : ℝ)) :
    4 * Real.exp (-t ^ (9 / 10 : ℝ)) ≤ t ^ (-C₀) := by
  have h0 : 0 < t := by linarith
  have hl : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have h1 : (4 : ℝ) ≤ Real.exp (2 * Real.log t) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log h0]
    norm_num
    nlinarith
  calc 4 * Real.exp (-t ^ (9 / 10 : ℝ))
      ≤ Real.exp (2 * Real.log t) * Real.exp (-((|C₀| + 2) * Real.log t)) := by gcongr
    _ = Real.exp (-|C₀| * Real.log t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-C₀ * Real.log t) := by gcongr; exact le_abs_self C₀
    _ = _ := by rw [Real.rpow_def_of_pos h0, mul_comm]

/-- The factor `e^{4 ε r}` of the removal at `ε = t^{-600}`, `r = t`. -/
theorem factor_le {t : ℝ} (ht : 10 ≤ t) :
    Real.exp (4 * t ^ (-600 : ℝ) * t) ≤ 1 + t ^ (-500 : ℝ) := by
  have h0 : 0 < t := by linarith
  have h1 : 1 ≤ t := by linarith
  have e : 4 * t ^ (-600 : ℝ) * t = 4 * t ^ (-599 : ℝ) := by
    rw [mul_assoc]; congr 1
    conv_lhs => rw [← Real.rpow_one t, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    norm_num
  have h2 : t ^ (-599 : ℝ) = t ^ (-99 : ℝ) * t ^ (-500 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have h3 : t ^ (-99 : ℝ) ≤ 1 / 10 := by
    calc t ^ (-99 : ℝ) ≤ t ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = t⁻¹ := Real.rpow_neg_one t
      _ ≤ 1 / 10 := by rw [one_div]; exact inv_anti₀ (by norm_num) ht
  have h4 : t ^ (-500 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have h5 : 0 < t ^ (-500 : ℝ) := by positivity
  set z := 4 * t ^ (-599 : ℝ) with hz
  have hz1 : z ≤ 2 / 5 * t ^ (-500 : ℝ) := by rw [hz, h2]; nlinarith
  have hz0 : 0 ≤ z := by positivity
  rw [e]
  have h6 := Real.exp_bound_div_one_sub_of_interval hz0 (by linarith : z < 1)
  refine h6.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The additive error of the removal at one level. -/
theorem removal_error {t x c₀ W C₂ C₄ a T ρ S : ℝ} (ht : 0 ≤ t) (hc₀ : c₀ ≤ 1) (hW0 : 0 ≤ W)
    (hW : W ≤ 2 * Real.exp x) (hC₂ : 0 < C₂) (hC₄ : 0 < C₄) (ha0 : 0 ≤ a) (ha : a ≤ 1)
    (hT : T ≤ 2 * Real.exp (-t)) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 32 * C₄ * Real.exp (-t))
    (hS : S ≤ Real.exp (-t)) (hT0 : 0 ≤ T) (hS0 : 0 ≤ S) :
    C₂ * (W ^ 4 * (a * (Real.exp (-t) + Real.exp (-(c₀ * t))) + T + ρ + S)) ≤
      C₂ * (16 * (5 + 32 * C₄)) * Real.exp (4 * x) * Real.exp (-(c₀ * t)) := by
  have h1 : Real.exp (-t) ≤ Real.exp (-(c₀ * t)) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : W ^ 4 ≤ 16 * Real.exp (4 * x) := by
    calc W ^ 4 ≤ (2 * Real.exp x) ^ 4 := by gcongr
      _ = 16 * Real.exp x ^ 4 := by ring
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have h3 : a * (Real.exp (-t) + Real.exp (-(c₀ * t))) + T + ρ + S ≤
      (5 + 32 * C₄) * Real.exp (-(c₀ * t)) := by
    have h4 : a * (Real.exp (-t) + Real.exp (-(c₀ * t))) ≤ 1 * (2 * Real.exp (-(c₀ * t))) := by
      gcongr; linarith
    have h5 : 32 * C₄ * Real.exp (-t) ≤ 32 * C₄ * Real.exp (-(c₀ * t)) := by gcongr
    nlinarith
  calc _ ≤ C₂ * (16 * Real.exp (4 * x) * ((5 + 32 * C₄) * Real.exp (-(c₀ * t)))) := by gcongr
    _ = _ := by ring

/-- The cap at `L₁ = e^{(3A+3)t}`. -/
theorem cap_le {A t x W Q C₄ : ℝ} (hx : x ≤ 1 / 2 * t) (hC₄ : 0 < C₄) (hW0 : 0 ≤ W) (hQ0 : 0 ≤ Q)
    (hW : W ≤ 2 * Real.exp x) (hQ : Q ≤ 2 * Real.exp (A * t)) (ht : 0 ≤ t) :
    C₄ * (W * Q) ^ 2 * Real.sqrt (Q ^ 2) / Real.exp ((3 * A + 3) * t) ≤
      32 * C₄ * Real.exp (-t) := by
  rw [Real.sqrt_sq hQ0, div_le_iff₀ (Real.exp_pos _)]
  calc C₄ * (W * Q) ^ 2 * Q
      ≤ C₄ * (2 * Real.exp x * (2 * Real.exp (A * t))) ^ 2 * (2 * Real.exp (A * t)) := by gcongr
    _ = 32 * C₄ * (Real.exp x ^ 2 * Real.exp (A * t) ^ 3) := by ring
    _ = 32 * C₄ * Real.exp (2 * x + 3 * (A * t)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    _ ≤ 32 * C₄ * Real.exp (-t + (3 * A + 3) * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

/-- (63.3) [disp:localize:3] at `ρ = e^{y/8}`: the error at one level. -/
theorem loc_le {t y z θ : ℝ} {N₀ N : ℕ} (h1 : Real.exp y ≤ N₀) (h2 : Real.exp y ≤ N)
    (g4 : Real.exp (-(3 / 2 * y)) ≤ θ) (g5 : Real.exp (1 / 2 * y) * Real.exp (-z) ≤ θ)
    (g6 : Real.exp (-t) ≤ θ) :
    locError 1 t (Real.exp (y / 8)) (Real.exp (-z)) N₀ N ≤ 3 * θ := by
  have e : Real.exp (y / 8) ^ 4 = Real.exp (1 / 2 * y) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h3 : Real.exp y ≤ ((min N₀ N : ℕ) : ℝ) := by rw [Nat.cast_min]; exact le_min h1 h2
  have h4 : Real.exp (1 / 2 * y) / ((min N₀ N : ℕ) : ℝ) ^ 2 ≤ Real.exp (-(3 / 2 * y)) := by
    have h5 : (0 : ℝ) < ((min N₀ N : ℕ) : ℝ) := (Real.exp_pos y).trans_le h3
    rw [div_le_iff₀ (by positivity)]
    calc Real.exp (1 / 2 * y) = Real.exp (-(3 / 2 * y)) * Real.exp y ^ 2 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  unfold locError
  rw [e, one_mul, mul_comm (Real.exp (-z))]
  linarith

/-- The screen (63.1) [disp:localize:1] at the distance `ρ/(100 ⌈t⌉)` from the layer profile. -/
theorem screen_le {t y Q η D D₂ θ : ℝ} (ht : 10 ≤ t) (hQ : 0 ≤ Q) (hη : η ≤ 1 / 2)
    (hD : D₂ + 1 ≤ D) (hθ : θ ≤ 1)
    (g : 20000 * (6 + |D₂|) * t ^ 2 * Real.exp (5 / 2 * Q) * Real.exp (-(1 / 8 * y)) ≤ θ) :
    5 * (100 : ℝ) ≤ Real.exp (y / 8) / (100 * ⌈t⌉₊) ∧
      Real.exp (-((Real.exp (y / 8) / (100 * ⌈t⌉₊) / 100 - 5) * Real.exp (-((2 + η) * Q)))) +
        Real.exp (-(D * t)) ≤ Real.exp (-(D₂ * t)) := by
  have h0 : 0 < t := by linarith
  have hc : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one h0.le]
  have hc0 : (0 : ℝ) < ⌈t⌉₊ := by exact_mod_cast Nat.ceil_pos.2 h0
  have h1 : 20000 * (6 + |D₂|) * t ^ 2 * Real.exp (5 / 2 * Q) ≤ Real.exp (y / 8) := by
    have h2 := mul_le_mul_of_nonneg_right (g.trans hθ) (Real.exp_pos (y / 8)).le
    rw [mul_assoc, ← Real.exp_add, one_mul,
      show -(1 / 8 * y) + y / 8 = 0 by ring, Real.exp_zero, mul_one] at h2
    exact h2
  have hE : 1 ≤ Real.exp (5 / 2 * Q) := Real.one_le_exp (by positivity)
  have h3 : (6 + |D₂|) * t * Real.exp (5 / 2 * Q) ≤
      Real.exp (y / 8) / (100 * ⌈t⌉₊) / 100 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    calc (6 + |D₂|) * t * Real.exp (5 / 2 * Q) * (100 * ⌈t⌉₊ * 100)
        ≤ (6 + |D₂|) * t * Real.exp (5 / 2 * Q) * (100 * (2 * t) * 100) := by gcongr
      _ = 20000 * (6 + |D₂|) * t ^ 2 * Real.exp (5 / 2 * Q) := by ring
      _ ≤ _ := h1
  have hD0 := abs_nonneg D₂
  have h4 : 60 ≤ (6 + |D₂|) * t := by nlinarith
  set r := Real.exp (y / 8) / (100 * ⌈t⌉₊) with hr
  have h5 : 60 ≤ r / 100 := by nlinarith
  refine ⟨by linarith, ?_⟩
  have h6 : (|D₂| + 1) * t ≤ (r / 100 - 5) * Real.exp (-((2 + η) * Q)) := by
    have h7 : (|D₂| + 1) * t * Real.exp (5 / 2 * Q) ≤ r / 100 - 5 := by nlinarith
    calc (|D₂| + 1) * t = (|D₂| + 1) * t * Real.exp (5 / 2 * Q) * Real.exp (-(5 / 2 * Q)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ (r / 100 - 5) * Real.exp (-(5 / 2 * Q)) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ r / 100 - 5 := by linarith
          gcongr
          nlinarith
  have h7 : (D₂ + 1) * t ≤ (|D₂| + 1) * t := by gcongr; exact le_abs_self _
  have h8 : Real.exp (-((D₂ + 1) * t)) ≤ 1 / 2 * Real.exp (-(D₂ * t)) := by
    rw [show -((D₂ + 1) * t) = -t + -(D₂ * t) by ring, Real.exp_add]
    gcongr
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp t])
  have h9 : Real.exp (-((r / 100 - 5) * Real.exp (-((2 + η) * Q)))) ≤
      Real.exp (-((D₂ + 1) * t)) := Real.exp_le_exp.2 (by linarith)
  have h10 : Real.exp (-(D * t)) ≤ Real.exp (-((D₂ + 1) * t)) :=
    Real.exp_le_exp.2 (by nlinarith)
  linarith

/-- The energy at the mesh `1/q` is bounded for `|u| ≤ q`. -/
theorem energy_le {q : ℕ} {u : ℝ} (hq : (1 : ℝ) ≤ q) (hu : |u| ≤ q) :
    |meshEnergy (q : ℝ)⁻¹ u| ≤ 8 := by
  have hπ := Real.pi_gt_three
  have h0 : (0 : ℝ) < q := by linarith
  have hl : 0 ≤ Real.log q := Real.log_nonneg hq
  have hl2 : Real.log q ≤ q := (Real.log_le_sub_one_of_pos h0).trans (by linarith)
  have h1 : 0 ≤ Real.log q / (2 * Real.pi) := by positivity
  have h2 : Real.log q / (2 * Real.pi) ≤ q := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : |Real.log q / (2 * Real.pi) - u| ≤ 2 * q := by
    rw [abs_le] at *; constructor <;> linarith
  have h4 : ((q : ℝ)⁻¹) ^ 2 * (2 * q) ≤ 2 := by
    have : ((q : ℝ)⁻¹) ^ 2 * (2 * q) = 2 * (q : ℝ)⁻¹ := by field_simp
    rw [this]; linarith [inv_le_one_of_one_le₀ hq]
  unfold meshEnergy
  rw [one_div, inv_inv]
  calc |4 + ((q : ℝ)⁻¹) ^ 2 * (Real.log q / (2 * Real.pi) - u)|
      ≤ |(4 : ℝ)| + |((q : ℝ)⁻¹) ^ 2 * (Real.log q / (2 * Real.pi) - u)| := abs_add_le _ _
    _ = 4 + ((q : ℝ)⁻¹) ^ 2 * |Real.log q / (2 * Real.pi) - u| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((q : ℝ)⁻¹) ^ 2)]; norm_num
    _ ≤ 4 + ((q : ℝ)⁻¹) ^ 2 * (2 * q) := by gcongr
    _ ≤ 8 := by linarith

/-- The square of the inverse mesh against an exponential. -/
theorem mesh_sq_le {A t Q : ℝ} (h0 : 0 ≤ Q) (h : Q ≤ 2 * Real.exp (A * t)) (ht : 1 ≤ t) :
    Q ^ 2 ≤ Real.exp ((2 * A + 3) * t) := by
  calc Q ^ 2 ≤ (2 * Real.exp (A * t)) ^ 2 := by gcongr
    _ = 4 * Real.exp (2 * (A * t)) := by rw [mul_pow, ← Real.exp_natCast_mul]; norm_num
    _ ≤ Real.exp (3 * t) * Real.exp (2 * (A * t)) := by
        gcongr; linarith [Real.add_one_le_exp (3 * t)]
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The factor two is absorbed by the exponential. -/
theorem two_exp_le {y t C : ℝ} (h : y ≤ 1 / 2 * t) (ht : 10 ≤ t) (hC : 1 ≤ C) :
    2 * Real.exp y ≤ Real.exp (C * t) := by
  calc 2 * Real.exp y ≤ Real.exp (1 / 2 * t) * Real.exp (1 / 2 * t) := by
        gcongr; linarith [Real.add_one_le_exp (1 / 2 * t)]
    _ = Real.exp t := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- The energy of the start law is nonnegative. -/
theorem lateEnergy_nonneg {b q : ℕ} [NeZero b] [NeZero q] (s : TileScale) (t : Tile b q) (m : ℕ)
    [NeZero m] : 0 ≤ lateEnergy s t m := by
  unfold lateEnergy
  refine mul_nonneg (by positivity) (integral_nonneg fun w => div_nonneg ?_ (by positivity))
  rw [transEnergy_eq_sum_siteEnergy]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (by unfold scatW; positivity) (by unfold chordSq; positivity)

end AndersonEdge.StepT
