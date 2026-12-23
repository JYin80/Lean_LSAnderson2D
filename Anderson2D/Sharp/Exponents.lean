module

public import Anderson2D.Sharp.Volumes
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The exponent rows of Sections 28.2, 28.3 and 33.2

The exponents of the warm stage of Section 33.2 [inner:warm] and of Section 28.2 [low:M:s2], the
rank rows of (28.5) [low:M:5] and (28.6) [low:M:6], and the warm join functions `A(s)`, `B(s)`.
-/

@[expose] public section

open Filter

noncomputable section

namespace Anderson2D.Sharp

/-- `log M` is eventually below any positive multiple of any positive power of `M`. -/
private theorem log_le_rpow_eventually {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, C * Real.log M ≤ M ^ ε := by
  have h := (isLittleO_log_rpow_atTop hε).bound (inv_pos.mpr hC)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with M hM hM1
  have h1 : 0 ≤ Real.log M := Real.log_nonneg hM1.le
  have h2 : 0 ≤ M ^ ε := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] at hM
  calc C * Real.log M ≤ C * (C⁻¹ * M ^ ε) := by gcongr
    _ = M ^ ε := by field_simp

/-- A constant is eventually below any positive power of `M`. -/
private theorem const_le_rpow_eventually (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, C ≤ M ^ ε :=
  (tendsto_rpow_atTop hε).eventually_ge_atTop C

/-- `D^x = M^{x/10^4}` for `M ≥ 0`. -/
private theorem dPow_eq {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : dPow M x = M ^ (1 / 10000 * x) := by
  unfold dPow Transmission.transD
  rw [← Real.rpow_mul hM]

/-- `C log M · M^a ≤ M^b` eventually when `a < b`. -/
private theorem log_mul_rpow_le {C a b : ℝ} (hC : 0 < C) (hab : a < b) :
    ∀ᶠ M : ℝ in atTop, C * Real.log M * M ^ a ≤ M ^ b := by
  filter_upwards [log_le_rpow_eventually hC (sub_pos.mpr hab), eventually_gt_atTop (0 : ℝ)]
    with M hM hM0
  calc C * Real.log M * M ^ a ≤ M ^ (b - a) * M ^ a := by
        gcongr
    _ = M ^ b := by rw [← Real.rpow_add hM0]; ring_nf

/-- `C M^a ≤ M^b` eventually when `a < b`. -/
private theorem const_mul_rpow_le (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ M : ℝ in atTop, C * M ^ a ≤ M ^ b := by
  filter_upwards [const_le_rpow_eventually C (sub_pos.mpr hab), eventually_gt_atTop (0 : ℝ)]
    with M hM hM0
  calc C * M ^ a ≤ M ^ (b - a) * M ^ a := by
        gcongr
    _ = M ^ b := by rw [← Real.rpow_add hM0]; ring_nf

/-- `d = 10^{-10}` of Section 33.2 [inner:warm]. -/
def warmD : ℝ := 1 / 10 ^ 10

/-- `a_0 = 10^{-8}/32` of Section 33.2 [inner:warm]. -/
def warmA0 : ℝ := 1 / 10 ^ 8 / 32

/-- `b_j = .0001/32` of Section 33.2 [inner:warm]. -/
def warmBJ : ℝ := 1 / 10000 / 32

/-- `b_c = .0002/32` of Section 33.2 [inner:warm]. -/
def warmBC : ℝ := 2 / 10000 / 32

/-- `γ_* = (.45/.95) θ = 63/950` with `θ = .14` of Section 28.2 [low:M:s2]. -/
def rankGamma : ℝ := 63 / 950

/-- Rows R1–R5 of (28.5) [low:M:5] and (28.6) [low:M:6], with `q = 10^{-4}`: exact
installation (`C Λ M^{-1+.0035+.00014+q(2b_c+b_j)} ≤ M^{-.003}`, count
`C M^{.00014+q(2b_c+b_j)-.003γ_*} < 1`), the mass bound at `Ξ = D`, the rank factor
`C D^{-.003γ_*+2b_c+b_j} ≤ D^{-.00018}` and the unrestricted factor
`C D^{2b_c+b_j} ≤ D^{.000016}`. -/
theorem rank_rows {C : ℝ} (hC : 0 < C) :
    ∀ᶠ M in atTop,
      C * Real.log M *
          M ^ (-1 + 35 / 10000 + 14 / 100000 + 1 / 10000 * (2 * warmBC + warmBJ)) ≤
        M ^ (-(3 / 1000) : ℝ) ∧
      C * M ^ (14 / 100000 + 1 / 10000 * (2 * warmBC + warmBJ) - 3 / 1000 * rankGamma) < 1 ∧
      C * Real.log M * dPow M (35 / 10000 - 105 / 10000 + 2 * warmBC + warmBJ) ≤
        dPow M (-(3 / 1000)) ∧
      C * dPow M (-(3 / 1000) * rankGamma + 2 * warmBC + warmBJ) ≤ dPow M (-(18 / 100000)) ∧
      C * dPow M (2 * warmBC + warmBJ) ≤ dPow M (16 / 1000000) := by
  have hBC : 2 * warmBC + warmBJ = 1 / 64000 := by unfold warmBC warmBJ; norm_num
  have hG : rankGamma = 63 / 950 := rfl
  rw [hBC, hG]
  have h1 := log_mul_rpow_le hC (a := -1 + 35 / 10000 + 14 / 100000 + 1 / 10000 * (1 / 64000))
    (b := -(3 / 1000)) (by norm_num)
  have h2 := const_mul_rpow_le C
    (a := 14 / 100000 + 1 / 10000 * (1 / 64000) - 3 / 1000 * (63 / 950))
    (b := (14 / 100000 + 1 / 10000 * (1 / 64000) - 3 / 1000 * (63 / 950)) / 2) (by norm_num)
  have h3 := log_mul_rpow_le hC (a := 1 / 10000 * (35 / 10000 - 105 / 10000 + 2 * warmBC + warmBJ))
    (b := 1 / 10000 * (-(3 / 1000))) (by unfold warmBC warmBJ; norm_num)
  have h4 := const_mul_rpow_le C
    (a := 1 / 10000 * (-(3 / 1000) * (63 / 950) + 2 * warmBC + warmBJ))
    (b := 1 / 10000 * (-(18 / 100000))) (by unfold warmBC warmBJ; norm_num)
  have h5 := const_mul_rpow_le C (a := 1 / 10000 * (1 / 64000)) (b := 1 / 10000 * (16 / 1000000))
    (by norm_num)
  filter_upwards [h1, h2, h3, h4, h5, eventually_gt_atTop (1 : ℝ)] with M m1 m2 m3 m4 m5 hM
  have hM0 : (0 : ℝ) ≤ M := by linarith
  refine ⟨m1, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ _ := m2
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hM (by norm_num)
  · rw [dPow_eq hM0, dPow_eq hM0]; exact m3
  · rw [dPow_eq hM0, dPow_eq hM0]; exact m4
  · rw [dPow_eq hM0, dPow_eq hM0]; exact m5

end Anderson2D.Sharp
