module

public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.Scalar

/-!
# The row tests after a join

The restart of the row tests after the correction at a join (Proposition 8 [wa:prop], §14.5 and
§14.7). For the states `d₋` before the jump and `d` after it, put `r = ρ_{xz}/R`,
`h = exp((δζr)^b)` and `w = (δζr)^{400}h^τ`, the weights of §14.5 at the ramp value `ζ`.
Assume `ζ ≤ 1/2`, `ζ^b ≤ τ/2`, the row test (14.11) [wa:high] and the fourth test (14.12)
[wa:decline] of `d₋` with ratio `1` at ramp `1`, and the weighted column bounds of (15.5)
[co:weighted] with a small constant. Then `d` satisfies the tests at ramp `ζ` with ratio `1/4`,
`sup_x‖hY_x‖₂² ≤ 16` and `Z_h ≤ 64`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump
open scoped Topology

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The weights -/

/-- The constant `M(b) = (400/(eb))^{400/b}` of the bound `w ≤ M(b)·exp(qr^b)`. -/
def restart_wtConst (b : ℝ) : ℝ := (400 / (Real.exp 1 * b)) ^ (400 / b)

/-- `0 ≤ M(b)` for `b > 0`. -/
theorem restart_wtConst_nonneg {b : ℝ} (hb : 0 < b) : 0 ≤ restart_wtConst b :=
  Real.rpow_nonneg (by positivity) _

private theorem restart_rpow_le_exp {a V : ℝ} (ha : 0 < a) (hV : 0 ≤ V) :
    V ^ a ≤ (a / Real.exp 1) ^ a * Real.exp V := by
  rcases hV.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow ha.ne']
    positivity
  · have ha' : 0 < a / Real.exp 1 := div_pos ha (Real.exp_pos 1)
    rw [Real.rpow_def_of_pos h, Real.rpow_def_of_pos ha', ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log (V / a) ≤ V / a - 1 := Real.log_le_sub_one_of_pos (div_pos h ha)
    rw [Real.log_div h.ne' ha.ne'] at h1
    rw [Real.log_div ha.ne' (Real.exp_pos 1).ne', Real.log_exp]
    have h2 := mul_le_mul_of_nonneg_right h1 ha.le
    have h3 : (V / a - 1) * a = V - a := by field_simp
    nlinarith

/-- `h² ≤ e² + w₁²` for `ζ ≤ 1` with `ζ^b ≤ τ`, where `w₁` is the row weight of §14.5 at
ramp `1`. -/
theorem restart_rowH_sq_le {δ ζ b τ r : ℝ} (hδ : 0 < δ) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hb : 0 < b) (hζτ : ζ ^ b ≤ τ) (hr : 0 ≤ r) :
    rowH δ ζ b r ^ 2 ≤ Real.exp 2 + rowWt δ 1 b τ r ^ 2 := by
  have hsq : ∀ x : ℝ, Real.exp x ^ 2 = Real.exp (2 * x) := fun x => by
    rw [sq, ← Real.exp_add, two_mul]
  have hH : rowH δ ζ b r ^ 2 = Real.exp (2 * (δ * ζ * r) ^ b) := hsq _
  have hsplit : (δ * ζ * r) ^ b = ζ ^ b * (δ * r) ^ b := by
    rw [show δ * ζ * r = ζ * (δ * r) by ring, Real.mul_rpow hζ (mul_nonneg hδ.le hr)]
  rcases le_or_gt (δ * r) 1 with h | h
  · have h' : δ * ζ * r ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hζ1 (mul_nonneg hδ.le hr)
      nlinarith
    have h1 : (δ * ζ * r) ^ b ≤ 1 :=
      Real.rpow_le_one (mul_nonneg (mul_nonneg hδ.le hζ) hr) h' hb.le
    have h2 : rowH δ ζ b r ^ 2 ≤ Real.exp 2 := by
      rw [hH]
      exact Real.exp_le_exp.2 (by linarith)
    have := sq_nonneg (rowWt δ 1 b τ r)
    linarith
  · have hw : rowWt δ 1 b τ r = (δ * r) ^ (400 : ℕ) * Real.exp ((δ * r) ^ b * τ) := by
      unfold rowWt rowH
      rw [← Real.exp_mul, mul_one]
    have h400 : (1 : ℝ) ≤ (δ * r) ^ (400 : ℕ) := one_le_pow₀ h.le
    have hexp : Real.exp ((δ * r) ^ b * τ) ≤ rowWt δ 1 b τ r := by
      rw [hw]
      exact le_mul_of_one_le_left (Real.exp_nonneg _) h400
    have h2 : rowH δ ζ b r ≤ Real.exp ((δ * r) ^ b * τ) := by
      refine Real.exp_le_exp.2 ?_
      rw [hsplit, mul_comm (ζ ^ b)]
      exact mul_le_mul_of_nonneg_left hζτ (Real.rpow_nonneg (mul_nonneg hδ.le hr) _)
    have h3 : rowH δ ζ b r ^ 2 ≤ rowWt δ 1 b τ r ^ 2 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) (h2.trans hexp) 2
    have := Real.exp_nonneg 2
    linarith

/-- `w ≤ ζ^{400}w₁` for `0 ≤ ζ ≤ 1`, where `w₁` is the row weight of §14.5 at ramp `1`. -/
theorem restart_rowWt_le {δ ζ b τ r : ℝ} (hδ : 0 < δ) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hb : 0 < b) (hτ : 0 ≤ τ) (hr : 0 ≤ r) :
    rowWt δ ζ b τ r ≤ ζ ^ (400 : ℕ) * rowWt δ 1 b τ r := by
  unfold rowWt rowH
  rw [← Real.exp_mul, ← Real.exp_mul, show δ * ζ * r = ζ * (δ * r) by ring,
    show δ * 1 * r = δ * r by ring, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (pow_nonneg (mul_nonneg hδ.le hr) _)) (pow_nonneg hζ _)
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (mul_nonneg hζ (mul_nonneg hδ.le hr)) ?_ hb.le) hτ
  exact mul_le_of_le_one_left (mul_nonneg hδ.le hr) hζ1

/-- `h ≤ exp(qr^b)` when `(δζ)^b ≤ q`. -/
theorem restart_rowH_le_exp {δ ζ b q r : ℝ} (hδζ : 0 ≤ δ * ζ) (hq : (δ * ζ) ^ b ≤ q)
    (hr : 0 ≤ r) : rowH δ ζ b r ≤ Real.exp (q * r ^ b) := by
  refine Real.exp_le_exp.2 ?_
  rw [Real.mul_rpow hδζ hr]
  exact mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hr _)

/-- `w ≤ M(b)·exp(qr^b)` when `(δζ)^b ≤ q/4` and `τ(δζ)^b ≤ q/4`. -/
theorem restart_rowWt_le_exp {δ ζ b τ q r : ℝ} (hδζ : 0 ≤ δ * ζ) (hb : 0 < b)
    (hq : (δ * ζ) ^ b ≤ q / 4) (hτq : τ * (δ * ζ) ^ b ≤ q / 4) (hr : 0 ≤ r) :
    rowWt δ ζ b τ r ≤ restart_wtConst b * Real.exp (q * r ^ b) := by
  have ha : (0 : ℝ) < 400 / b := by positivity
  set u : ℝ := (δ * ζ * r) ^ b with hu
  have hbase : 0 ≤ δ * ζ * r := mul_nonneg hδζ hr
  have hu0 : 0 ≤ u := Real.rpow_nonneg hbase _
  have hq0 : 0 ≤ q / 4 := (Real.rpow_nonneg hδζ b).trans hq
  have hrb : 0 ≤ r ^ b := Real.rpow_nonneg hr _
  have huV : u ≤ q / 4 * r ^ b := by
    rw [hu, Real.mul_rpow hδζ hr]
    exact mul_le_mul_of_nonneg_right hq hrb
  have h400 : (δ * ζ * r) ^ (400 : ℕ) = u ^ (400 / b) := by
    rw [hu, ← Real.rpow_mul hbase, mul_div_cancel₀ _ hb.ne',
      show (400 : ℝ) = ((400 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hP : (δ * ζ * r) ^ (400 : ℕ) ≤ restart_wtConst b * Real.exp (q / 4 * r ^ b) := by
    rw [h400]
    refine (Real.rpow_le_rpow hu0 huV ha.le).trans ?_
    refine (restart_rpow_le_exp ha (mul_nonneg hq0 hrb)).trans (le_of_eq ?_)
    rw [restart_wtConst, div_div, mul_comm b]
  have hE : rowH δ ζ b r ^ τ ≤ Real.exp (q / 4 * r ^ b) := by
    rw [rowH, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    rw [Real.mul_rpow hδζ hr, mul_right_comm, mul_comm ((δ * ζ) ^ b) τ]
    exact mul_le_mul_of_nonneg_right hτq hrb
  have hM := restart_wtConst_nonneg hb
  calc rowWt δ ζ b τ r
      ≤ (restart_wtConst b * Real.exp (q / 4 * r ^ b)) * Real.exp (q / 4 * r ^ b) := by
        refine mul_le_mul hP hE (Real.rpow_nonneg (Real.exp_nonneg _) _)
          (mul_nonneg hM (Real.exp_nonneg _))
    _ ≤ restart_wtConst b * Real.exp (q * r ^ b) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
        have := mul_nonneg hq0 hrb
        nlinarith

/-! ### Columns of a positive solution -/

private theorem restart_norm_C_comm (d : RespData l) (hd : RootState d) (x z : Site l) :
    ‖d.C z x‖ = ‖d.C x z‖ := by
  obtain ⟨-, -, hrev, -, hmass, -, -⟩ := field_markov d hd
  have hm : 0 < d.m := hd.2.1
  have h := hrev x z
  have e : ∀ u v : Site l, d.mass u * d.P u v = ‖d.C u v‖ ^ 2 / d.m := by
    intro u v
    have hu := (hmass u).ne'
    have hv := (hmass v).ne'
    rw [RespData.P, RespData.D]
    field_simp
  rw [e x z, e z x, div_left_inj₀ hm.ne'] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h.symm

/-- At a positive solution the column `Y_x = Ce_x/√(Kc_x)` of §14 has `|Y_x(z)|² = 𝒫_xz`. -/
theorem restart_colY_norm_sq (d : RespData l) (hd : RootState d) (x z : Site l) :
    ‖colY d x z‖ ^ 2 = d.P x z := by
  obtain ⟨-, -, -, -, hmass, -, -⟩ := field_markov d hd
  have hm : 0 < d.m := hd.2.1
  have hx := (hmass x).ne'
  have hz := (hmass z).ne'
  have hpos : 0 ≤ d.m * d.mass x := mul_nonneg hm.le (hmass x).le
  change ‖d.C z x / ((Real.sqrt (d.m * d.mass x) : ℝ) : ℂ)‖ ^ 2 = d.P x z
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt hpos, restart_norm_C_comm d hd x z, RespData.P, RespData.D]
  field_simp

/-- At a positive solution `c_z D_xz² = |Y_x(z)|⁴/c_z`. -/
theorem restart_mass_D_sq (d : RespData l) (hd : RootState d) (x z : Site l) :
    d.mass z * d.D x z ^ 2 = ‖colY d x z‖ ^ 4 / d.mass z := by
  obtain ⟨-, -, -, -, hmass, -, -⟩ := field_markov d hd
  have hz := (hmass z).ne'
  have h : d.D x z = ‖colY d x z‖ ^ 2 / d.mass z := by
    rw [restart_colY_norm_sq d hd, RespData.P, mul_div_cancel_left₀ _ hz]
  rw [h]
  field_simp

omit [NeZero l] in
private theorem restart_torusDist_comm (x z : Site l) : torusDist x z = torusDist z x := by
  unfold torusDist cyclicDist
  rw [min_comm (x.1 - z.1).val, min_comm (x.2 - z.2).val]

private theorem restart_setWeight_norm (d : RespData l) (q b R : ℝ) (x z : Site l)
    (v : Site l → ℂ) :
    ‖(setWeight d q b R {x} *ᵥ v) z‖ = Real.exp (q * rDist d R x z ^ b) * ‖v z‖ := by
  have h : rhoSet d z {x} = d.rho x z := by
    rw [rhoSet, Finset.coe_singleton, Set.image_singleton, csInf_singleton]
    simp only [RespData.rho, restart_torusDist_comm z x]
  rw [setWeight, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), h, rDist]

private theorem restart_wNorm_two_eq (c : Site l → ℝ) (v : Site l → ℂ) :
    wNorm 2 c v = Real.sqrt (∑ z, ‖v z‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_two]

private theorem restart_wNorm_four_eq (c : Site l → ℝ) (v : Site l → ℂ) :
    wNorm 4 c v = (∑ z, (c z)⁻¹ * ‖v z‖ ^ 4) ^ (((4 : ℕ) : ℝ)⁻¹) := by
  rw [wNorm]
  congr 1
  · refine Finset.sum_congr rfl fun z _ => ?_
    have h4 : ‖v z‖ ^ (4 : ℝ) = ‖v z‖ ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast ‖v z‖ 4
    rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one, h4]
  · norm_num

private theorem restart_sum_two_of_wNorm (c : Site l → ℝ) (v : Site l → ℂ) {T : ℝ}
    (h : wNorm 2 c v ≤ T) : ∑ z, ‖v z‖ ^ 2 ≤ T ^ 2 ∧ 0 ≤ T := by
  rw [restart_wNorm_two_eq] at h
  have hT : 0 ≤ T := (Real.sqrt_nonneg _).trans h
  exact ⟨(Real.sqrt_le_left hT).1 h, hT⟩

private theorem restart_sum_four_of_wNorm (c : Site l → ℝ) (hc : ∀ z, 0 < c z)
    (v : Site l → ℂ) {T : ℝ} (h : wNorm 4 c v ≤ T) :
    ∑ z, (c z)⁻¹ * ‖v z‖ ^ 4 ≤ T ^ 4 ∧ 0 ≤ T := by
  have hS : 0 ≤ ∑ z, (c z)⁻¹ * ‖v z‖ ^ 4 :=
    Finset.sum_nonneg fun z _ => mul_nonneg (inv_nonneg.2 (hc z).le) (pow_nonneg (norm_nonneg _) _)
  rw [restart_wNorm_four_eq] at h
  have hT : 0 ≤ T := (Real.rpow_nonneg hS _).trans h
  refine ⟨?_, hT⟩
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hS _) h 4
  rwa [Real.rpow_inv_natCast_pow hS (by norm_num)] at h2

private theorem restart_sum_pow_le {n : ℕ} (hn : n ≠ 0) (f g h : Site l → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) (hle : ∀ i, h i ≤ f i + g i) {F G : ℝ}
    (hF0 : 0 ≤ F) (hG0 : 0 ≤ G) (hF : ∑ i, f i ^ n ≤ F ^ n) (hG : ∑ i, g i ^ n ≤ G ^ n) :
    ∑ i, h i ^ n ≤ (F + G) ^ n := by
  have hp : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hS : 0 ≤ ∑ i, (f i + g i) ^ n :=
    Finset.sum_nonneg fun i _ => pow_nonneg (add_nonneg (hf i) (hg i)) n
  have hmink := Real.Lp_add_le_of_nonneg Finset.univ hp (fun i _ => hf i) (fun i _ => hg i)
  simp only [Real.rpow_natCast, one_div] at hmink
  have root : ∀ a : Site l → ℝ, (∀ i, 0 ≤ a i) → ∀ B : ℝ, 0 ≤ B → ∑ i, a i ^ n ≤ B ^ n →
      (∑ i, a i ^ n) ^ ((n : ℝ)⁻¹) ≤ B := by
    intro a ha B hB hab
    have := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (ha i) n) hab
      (inv_nonneg.2 (Nat.cast_nonneg n))
    rwa [Real.pow_rpow_inv_natCast hB hn] at this
  have h1 : (∑ i, (f i + g i) ^ n) ^ ((n : ℝ)⁻¹) ≤ F + G :=
    hmink.trans (add_le_add (root f hf F hF0 hF) (root g hg G hG0 hG))
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hS _) h1 n
  rw [Real.rpow_inv_natCast_pow hS hn] at h2
  exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hh i) (hle i) n).trans h2

/-! ### The tests after the jump -/

/-- Proposition 8 [wa:prop], §14.7, the row tests after a jump at one state. Let `d₋`, `d` be
positive solutions with equal `𝔪` and `β`, `y ≤ 2` after the jump and `c₋ ≤ 16c`. Let `ζ ≤ 1/2`,
`ζ^b ≤ τ/2`, `(δζ)^b ≤ q`, `w ≤ M·exp(qr^b)`, and let the columns satisfy (15.5) [co:weighted]
at `q` with bound `ξ ≤ 1` (mass `c₋`), where `Mξ ≤ 1/4`, and from `j₀` also with bound `ξA`
(mass `c`), where `MξA ≤ 1/4`.
If `d₋` satisfies (14.11) [wa:high] and (14.12) [wa:decline] with ratio `1` at ramp `1`, then
`sup_x‖hY_x‖₂² ≤ 16` and `Z_h ≤ 64` for `d`, and `d` satisfies the tests of §14.5 at ramp `ζ`
with ratio `1/4`. -/
theorem restart_state {dpre d : RespData l} (h₀ : RootState dpre) (h₁ : RootState d)
    (hm : d.m = dpre.m) (hβ : d.β = dpre.β) (hy : ∀ x, d.y x ≤ 2)
    (hmass : ∀ x, dpre.mass x ≤ 16 * d.mass x) {R δ ζ b τ q M ξ A 𝔪 DS j₀ s : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hζ0 : 0 < ζ) (hζ : ζ ≤ 1 / 2) (hb : 0 < b)
    (hζτ : ζ ^ b ≤ τ / 2) (hq : (δ * ζ) ^ b ≤ q) (hM0 : 0 ≤ M)
    (hM : ∀ x z, rowWt δ ζ b τ (rDist dpre R x z) ≤
      M * Real.exp (q * rDist dpre R x z ^ b))
    (hξ : ξ ≤ 1) (hMξ : M * ξ ≤ 1 / 4) (hMξA : j₀ ≤ s → M * (ξ * A) ≤ 1 / 4)
    (h2 : ∀ x, wNorm 2 dpre.mass (setWeight dpre q b R {x} *ᵥ (colY d x - colY dpre x)) ≤ ξ)
    (h4 : j₀ ≤ s → ∀ x,
      wNorm 4 d.mass (setWeight dpre q b R {x} *ᵥ (colY d x - colY dpre x)) ≤ ξ * A)
    (hrow : ∀ x, ∑ z, rowWt δ 1 b τ (rDist dpre R x z) ^ 2 * dpre.P x z ≤ 1)
    (hfour : j₀ ≤ s → ∀ x, ∑ z, dpre.mass z * rowWt δ 1 b τ (rDist dpre R x z) ^ 4 *
      dpre.D x z ^ 2 ≤ rowB4 𝔪 j₀ s)
    (h𝔪 : 0 ≤ 𝔪) (h64 : 64 ≤ 𝔪 ^ (DS + 4)) :
    (∀ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖colY d x z‖ ^ 2 ≤ 16) ∧
      (∑ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2) / ((l : ℝ) ^ 2 * d.β) ≤ 64 ∧
      RowLine d 𝔪 (l : ℝ) DS R δ ζ b τ j₀ s (1 / 4) := by
  have hrd : ∀ x z, rDist d R x z = rDist dpre R x z := fun x z => by
    simp only [rDist, RespData.rho, RespData.h, hm, hβ]
  have hr0 : ∀ x z, 0 ≤ rDist dpre R x z := fun x z =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hR.le
  have hrsym : ∀ x z, rDist dpre R x z = rDist dpre R z x := fun x z => by
    simp only [rDist, RespData.rho, restart_torusDist_comm x z]
  have hτ : 0 ≤ τ := by
    have := Real.rpow_nonneg hζ0.le b
    linarith
  have hζ1 : ζ ≤ 1 := hζ.trans (by norm_num)
  have hδζ : 0 ≤ δ * ζ := mul_nonneg hδ.le hζ0.le
  obtain ⟨-, hPsum, -, -, hmass0, -, -⟩ := field_markov dpre h₀
  obtain ⟨-, -, -, -, hmass1, -, -⟩ := field_markov d h₁
  have hw0 : ∀ z' r : ℝ, 0 ≤ r → 0 ≤ z' → 0 ≤ rowWt δ z' b τ r := fun z' r hr hz' =>
    mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg hδ.le hz') hr) _)
      (Real.rpow_nonneg (Real.exp_nonneg _) _)
  have hH0 : ∀ r : ℝ, 0 ≤ rowH δ ζ b r := fun r => Real.exp_nonneg _
  have hsplit : ∀ x z, ‖colY d x z‖ ≤
      ‖colY dpre x z‖ + ‖(colY d x - colY dpre x) z‖ := fun x z => by
    rw [Pi.sub_apply]
    exact norm_le_insert' _ _
  have hΔ2 : ∀ x, ∑ z, (Real.exp (q * rDist dpre R x z ^ b) *
      ‖(colY d x - colY dpre x) z‖) ^ 2 ≤ ξ ^ 2 ∧ 0 ≤ ξ := fun x => by
    have := restart_sum_two_of_wNorm _ _ (h2 x)
    simpa only [restart_setWeight_norm] using this
  have hξ0 : 0 ≤ ξ := (hΔ2 0).2
  have hrowH : ∀ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖colY d x z‖ ^ 2 ≤ 16 := by
    intro x
    have key := restart_sum_pow_le (l := l) two_ne_zero
      (fun z => rowH δ ζ b (rDist dpre R x z) * ‖colY dpre x z‖)
      (fun z => rowH δ ζ b (rDist dpre R x z) * ‖(colY d x - colY dpre x) z‖)
      (fun z => rowH δ ζ b (rDist dpre R x z) * ‖colY d x z‖)
      (fun z => mul_nonneg (hH0 _) (norm_nonneg _))
      (fun z => mul_nonneg (hH0 _) (norm_nonneg _))
      (fun z => mul_nonneg (hH0 _) (norm_nonneg _))
      (fun z => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hsplit x z) (hH0 _))
      (F := 3) (G := ξ) (by norm_num) hξ0 ?_ ?_
    · calc ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖colY d x z‖ ^ 2
          = ∑ z, (rowH δ ζ b (rDist dpre R x z) * ‖colY d x z‖) ^ 2 :=
            Finset.sum_congr rfl fun z _ => by rw [hrd, mul_pow]
        _ ≤ (3 + ξ) ^ 2 := key
        _ ≤ 16 := by nlinarith
    · have he : Real.exp 2 ≤ 8 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have := Real.exp_one_lt_d9
        have := Real.exp_pos 1
        nlinarith
      have h1 : ∀ z, (rowH δ ζ b (rDist dpre R x z) * ‖colY dpre x z‖) ^ 2 ≤
          Real.exp 2 * dpre.P x z + rowWt δ 1 b τ (rDist dpre R x z) ^ 2 * dpre.P x z := by
        intro z
        rw [mul_pow, restart_colY_norm_sq dpre h₀, ← add_mul]
        refine mul_le_mul_of_nonneg_right
          (restart_rowH_sq_le hδ hζ0.le hζ1 hb (hζτ.trans (by linarith)) (hr0 x z)) ?_
        rw [← restart_colY_norm_sq dpre h₀]
        positivity
      refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hPsum x, mul_one]
      have := hrow x
      linarith
    · refine (Finset.sum_le_sum fun z _ => ?_).trans (hΔ2 x).1
      refine pow_le_pow_left₀ (mul_nonneg (hH0 _) (norm_nonneg _)) ?_ 2
      exact mul_le_mul_of_nonneg_right (restart_rowH_le_exp hδζ hq (hr0 x z)) (norm_nonneg _)
  have hZ : (∑ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2) /
      ((l : ℝ) ^ 2 * d.β) ≤ 64 := by
    have hβ0 : 0 < d.β := h₁.1
    have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    rw [div_le_iff₀ (mul_pos (pow_pos hl 2) hβ0)]
    have hC : ∀ x z, ‖d.C z x‖ ^ 2 = d.β * d.y x ^ 2 * ‖colY d x z‖ ^ 2 := by
      intro x z
      have hm0 : 0 < d.m := h₁.2.1
      rw [restart_colY_norm_sq d h₁, RespData.P, RespData.D, restart_norm_C_comm d h₁ x z]
      have hx := (hmass1 x).ne'
      have hz := (hmass1 z).ne'
      have e : d.m * d.mass x = d.β * d.y x ^ 2 := by
        rw [RespData.mass, RespData.h]
        field_simp
      rw [← e]
      field_simp
    have hy0 : ∀ x, 0 ≤ d.y x := by
      intro x
      obtain ⟨-, -, H, E, -, hroot, -⟩ := h₁
      exact (hroot.2.2 x).le
    have hswap : ∑ x, ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖d.C x z‖ ^ 2 =
        ∑ x, d.β * d.y x ^ 2 * ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖colY d x z‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← restart_norm_C_comm d h₁ x z, hC]
      ring
    have hcard : ((Finset.univ : Finset (Site l)).card : ℝ) = (l : ℝ) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [hswap]
    calc ∑ x, d.β * d.y x ^ 2 * ∑ z, rowH δ ζ b (rDist d R x z) ^ 2 * ‖colY d x z‖ ^ 2
        ≤ ∑ _x : Site l, d.β * 4 * 16 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h4' : d.y x ^ 2 ≤ 4 := by
            have := hy x
            have := hy0 x
            nlinarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left h4' hβ0.le) (hrowH x)
            (Finset.sum_nonneg fun z _ => by positivity) (by positivity)
      _ = 64 * ((l : ℝ) ^ 2 * d.β) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
  refine ⟨hrowH, hZ, hZ.trans h64, fun x => ?_, fun hj x => ?_⟩
  · have key := restart_sum_pow_le (l := l) two_ne_zero
      (fun z => rowWt δ ζ b τ (rDist dpre R x z) * ‖colY dpre x z‖)
      (fun z => rowWt δ ζ b τ (rDist dpre R x z) * ‖(colY d x - colY dpre x) z‖)
      (fun z => rowWt δ ζ b τ (rDist dpre R x z) * ‖colY d x z‖)
      (fun z => mul_nonneg (hw0 ζ _ (hr0 x z) hζ0.le) (norm_nonneg _))
      (fun z => mul_nonneg (hw0 ζ _ (hr0 x z) hζ0.le) (norm_nonneg _))
      (fun z => mul_nonneg (hw0 ζ _ (hr0 x z) hζ0.le) (norm_nonneg _))
      (fun z => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hsplit x z) (hw0 ζ _ (hr0 x z) hζ0.le))
      (F := ζ ^ (400 : ℕ)) (G := M * ξ) (pow_nonneg hζ0.le _) (mul_nonneg hM0 hξ0) ?_ ?_
    · have h400 : ζ ^ (400 : ℕ) ≤ 1 / 4 := by
        calc ζ ^ (400 : ℕ) ≤ (1 / 2 : ℝ) ^ (400 : ℕ) := pow_le_pow_left₀ hζ0.le hζ _
          _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
          _ = 1 / 4 := by norm_num
      calc ∑ z, rowWt δ ζ b τ (rDist d R x z) ^ 2 * d.P x z
          = ∑ z, (rowWt δ ζ b τ (rDist dpre R x z) * ‖colY d x z‖) ^ 2 :=
            Finset.sum_congr rfl fun z _ => by
              rw [hrd, mul_pow, restart_colY_norm_sq d h₁]
        _ ≤ (ζ ^ (400 : ℕ) + M * ξ) ^ 2 := key
        _ ≤ (1 / 2) ^ 2 := by
            refine pow_le_pow_left₀ (add_nonneg (pow_nonneg hζ0.le _) (mul_nonneg hM0 hξ0)) ?_ 2
            linarith
        _ = 1 / 4 := by norm_num
    · have h1 : ∀ z, (rowWt δ ζ b τ (rDist dpre R x z) * ‖colY dpre x z‖) ^ 2 ≤
          (ζ ^ (400 : ℕ)) ^ 2 * (rowWt δ 1 b τ (rDist dpre R x z) ^ 2 * dpre.P x z) := by
        intro z
        rw [← restart_colY_norm_sq dpre h₀, ← mul_assoc, ← mul_pow (ζ ^ (400 : ℕ)), mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw0 ζ _ (hr0 x z) hζ0.le)
          (restart_rowWt_le hδ hζ0.le hζ1 hb hτ (hr0 x z)) 2) (sq_nonneg _)
      refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (hrow x)
    · have h1 : ∀ z, (rowWt δ ζ b τ (rDist dpre R x z) * ‖(colY d x - colY dpre x) z‖) ^ 2 ≤
          M ^ 2 * (Real.exp (q * rDist dpre R x z ^ b) *
            ‖(colY d x - colY dpre x) z‖) ^ 2 := by
        intro z
        rw [← mul_pow M, ← mul_assoc M]
        exact pow_le_pow_left₀ (mul_nonneg (hw0 ζ _ (hr0 x z) hζ0.le) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hM x z) (norm_nonneg _)) 2
      refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
      rw [← Finset.mul_sum, mul_pow]
      exact mul_le_mul_of_nonneg_left (hΔ2 x).1 (sq_nonneg _)
  · have hB : 1 ≤ rowB4 𝔪 j₀ s := by
      have := mul_nonneg (Real.rpow_nonneg h𝔪 (0.01 : ℝ)) (Real.exp_nonneg (-(s - j₀)))
      unfold rowB4
      linarith
    set B := rowB4 𝔪 j₀ s with hBdef
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    set β₄ : ℝ := B ^ (((4 : ℕ) : ℝ)⁻¹) with hβ₄
    have hβ₄4 : β₄ ^ 4 = B := Real.rpow_inv_natCast_pow hB0 (by norm_num)
    have hβ₄1 : 1 ≤ β₄ := Real.one_le_rpow hB (by positivity)
    have hβ₄0 : 0 ≤ β₄ := zero_le_one.trans hβ₄1
    set k : Site l → ℝ := fun z => ((d.mass z)⁻¹) ^ (((4 : ℕ) : ℝ)⁻¹) with hkdef
    have hk0 : ∀ z, 0 ≤ k z := fun z => Real.rpow_nonneg (inv_nonneg.2 (hmass1 z).le) _
    have hk4 : ∀ z, k z ^ 4 = (d.mass z)⁻¹ := fun z =>
      Real.rpow_inv_natCast_pow (inv_nonneg.2 (hmass1 z).le) (by norm_num)
    have hΔ4 := restart_sum_four_of_wNorm d.mass hmass1 _ (h4 hj x)
    simp only [restart_setWeight_norm] at hΔ4
    have hMξA' := hMξA hj
    have hξA0 : 0 ≤ ξ * A := hΔ4.2
    have key := restart_sum_pow_le (l := l) (n := 4) (by norm_num)
      (fun z => k z * (rowWt δ ζ b τ (rDist dpre R x z) * ‖colY dpre x z‖))
      (fun z => k z * (rowWt δ ζ b τ (rDist dpre R x z) * ‖(colY d x - colY dpre x) z‖))
      (fun z => k z * (rowWt δ ζ b τ (rDist dpre R x z) * ‖colY d x z‖))
      (fun z => mul_nonneg (hk0 z) (mul_nonneg (hw0 ζ _ (hr0 x z) hζ0.le) (norm_nonneg _)))
      (fun z => mul_nonneg (hk0 z) (mul_nonneg (hw0 ζ _ (hr0 x z) hζ0.le) (norm_nonneg _)))
      (fun z => mul_nonneg (hk0 z) (mul_nonneg (hw0 ζ _ (hr0 x z) hζ0.le) (norm_nonneg _)))
      (fun z => by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hsplit x z) (hw0 ζ _ (hr0 x z) hζ0.le)) (hk0 z))
      (F := 2 * ζ ^ (400 : ℕ) * β₄) (G := M * (ξ * A))
      (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hζ0.le _)) hβ₄0)
      (mul_nonneg hM0 hξA0) ?_ ?_
    · have h400 : 2 * ζ ^ (400 : ℕ) ≤ 1 / 4 := by
        have : ζ ^ (400 : ℕ) ≤ (1 / 2 : ℝ) ^ 3 :=
          (pow_le_pow_left₀ hζ0.le hζ _).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num))
        norm_num at this ⊢
        linarith
      calc ∑ z, d.mass z * rowWt δ ζ b τ (rDist d R x z) ^ 4 * d.D x z ^ 2
          = ∑ z, (k z * (rowWt δ ζ b τ (rDist dpre R x z) * ‖colY d x z‖)) ^ 4 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [hrd, mul_right_comm, restart_mass_D_sq d h₁, mul_pow, mul_pow, hk4]
            ring
        _ ≤ (2 * ζ ^ (400 : ℕ) * β₄ + M * (ξ * A)) ^ 4 := key
        _ ≤ (1 / 2 * β₄) ^ 4 := by
            refine pow_le_pow_left₀ (add_nonneg
              (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hζ0.le _)) hβ₄0)
              (mul_nonneg hM0 hξA0)) ?_ 4
            have h5 := mul_le_mul_of_nonneg_right h400 hβ₄0
            linarith
        _ ≤ 1 / 4 * B := by
            rw [mul_pow, hβ₄4]
            exact mul_le_mul_of_nonneg_right (by norm_num) hB0
    · have h1 : ∀ z, (k z * (rowWt δ ζ b τ (rDist dpre R x z) * ‖colY dpre x z‖)) ^ 4 ≤
          16 * (ζ ^ (400 : ℕ)) ^ 4 * (dpre.mass z * rowWt δ 1 b τ (rDist dpre R x z) ^ 4 *
            dpre.D x z ^ 2) := by
        intro z
        have hinv : (d.mass z)⁻¹ ≤ 16 * (dpre.mass z)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ (hmass1 z), mul_right_comm, ← div_eq_mul_inv,
            le_div_iff₀ (hmass0 z), one_mul]
          exact hmass z
        have hw := pow_le_pow_left₀ (hw0 ζ _ (hr0 x z) hζ0.le)
          (restart_rowWt_le hδ hζ0.le hζ1 hb hτ (hr0 x z)) 4
        rw [mul_right_comm (dpre.mass z), restart_mass_D_sq dpre h₀, mul_pow, mul_pow, hk4]
        calc (d.mass z)⁻¹ * (rowWt δ ζ b τ (rDist dpre R x z) ^ 4 * ‖colY dpre x z‖ ^ 4)
            ≤ 16 * (dpre.mass z)⁻¹ *
              ((ζ ^ (400 : ℕ) * rowWt δ 1 b τ (rDist dpre R x z)) ^ 4 *
                ‖colY dpre x z‖ ^ 4) :=
              mul_le_mul hinv
                (mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg _) _))
                (mul_nonneg (pow_nonneg (hw0 ζ _ (hr0 x z) hζ0.le) _)
                  (pow_nonneg (norm_nonneg _) _))
                (mul_nonneg (by norm_num) (inv_nonneg.2 (hmass0 z).le))
          _ = _ := by ring
      refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
      rw [← Finset.mul_sum]
      have h3 := mul_le_mul_of_nonneg_left (hfour hj x)
        (show (0 : ℝ) ≤ 16 * (ζ ^ (400 : ℕ)) ^ 4 from
          mul_nonneg (by norm_num) (pow_nonneg (pow_nonneg hζ0.le _) _))
      refine h3.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, hβ₄4]
      norm_num
    · have h1 : ∀ z,
          (k z * (rowWt δ ζ b τ (rDist dpre R x z) * ‖(colY d x - colY dpre x) z‖)) ^ 4 ≤
          M ^ 4 * ((d.mass z)⁻¹ * (Real.exp (q * rDist dpre R x z ^ b) *
            ‖(colY d x - colY dpre x) z‖) ^ 4) := by
        intro z
        rw [mul_pow, hk4, mul_left_comm (M ^ 4), ← mul_pow M, ← mul_assoc M]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hmass1 z).le)
        exact pow_le_pow_left₀ (mul_nonneg (hw0 ζ _ (hr0 x z) hζ0.le) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hM x z) (norm_nonneg _)) 4
      refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
      rw [← Finset.mul_sum, mul_pow M]
      exact mul_le_mul_of_nonneg_left hΔ4.1 (by positivity)

/-- Proposition 8 [wa:prop], §14.7, the row tests after a jump with the outputs (15.5)
[co:weighted] of Proposition 9 [co:jump], for large `𝔟`: `|y₋ − 1| ≤ 1/4`, the field moves by at
most `y₋t_*`, from `j₀` the allowance satisfies `A(s) ≤ 2𝔟^a`, `ζ ≤ 1/2`, `ζ^b ≤ τ/2`, and
`(δζ)^b`, `τ(δζ)^b` are at most a quarter of `a_endκ_w/(1600A_b)`. -/
theorem restart_join {b : ℝ} (hb : 0 < b) : ∀ᶠ 𝔟 : ℝ in atTop,
    ∀ (l : ℕ) [NeZero l] (dpre d : RespData l), RootState dpre → RootState d →
      d.m = dpre.m → d.β = dpre.β → (∀ x, |dpre.y x - 1| ≤ 1 / 4) →
      (∀ x, ‖d.ν x - dpre.ν x‖ ≤ |dpre.y x| * tStar 𝔟) →
    ∀ (A : ℝ → ℝ) (Ab aEnd s₀ s δ ζ τ 𝔪 DS j₀ : ℝ),
      (∀ q : ℝ, 0 ≤ q → q ≤ aEnd * kwExp / (1600 * Ab) →
        JumpWeighted' dpre.mass dpre d (𝔟 ^ (-bjExp)) (A s) q b (capLen 𝔟 s₀ s) ∧
          JumpWeighted' d.mass dpre d (𝔟 ^ (-bjExp)) (A s) q b (capLen 𝔟 s₀ s)) →
      (j₀ ≤ s → A s ≤ 2 * 𝔟 ^ aExp) → 0 < δ → 0 < ζ → ζ ≤ 1 / 2 → ζ ^ b ≤ τ / 2 →
      (δ * ζ) ^ b ≤ aEnd * kwExp / (1600 * Ab) / 4 →
      τ * (δ * ζ) ^ b ≤ aEnd * kwExp / (1600 * Ab) / 4 →
      (∀ x, ∑ z, rowWt δ 1 b τ (rDist dpre (capLen 𝔟 s₀ s) x z) ^ 2 * dpre.P x z ≤ 1) →
      (j₀ ≤ s → ∀ x, ∑ z, dpre.mass z * rowWt δ 1 b τ (rDist dpre (capLen 𝔟 s₀ s) x z) ^ 4 *
        dpre.D x z ^ 2 ≤ rowB4 𝔪 j₀ s) →
      0 ≤ 𝔪 → 64 ≤ 𝔪 ^ (DS + 4) →
      (∀ x, ∑ z, rowH δ ζ b (rDist d (capLen 𝔟 s₀ s) x z) ^ 2 * ‖colY d x z‖ ^ 2 ≤ 16) ∧
        (∑ x, ∑ z, rowH δ ζ b (rDist d (capLen 𝔟 s₀ s) x z) ^ 2 * ‖d.C x z‖ ^ 2) /
            ((l : ℝ) ^ 2 * d.β) ≤ 64 ∧
        RowLine d 𝔪 (l : ℝ) DS (capLen 𝔟 s₀ s) δ ζ b τ j₀ s (1 / 4) := by
  have hbj : (0 : ℝ) < bjExp := by norm_num [bjExp]
  have hab : (0 : ℝ) < bjExp - aExp := by norm_num [bjExp, aExp]
  have hbc : (0 : ℝ) < bcExp - 50 * kwExp := by norm_num [bcExp, kwExp]
  have hlim : ∀ (c : ℝ) {e : ℝ}, 0 < e → ∀ᶠ 𝔟 : ℝ in atTop, c * 𝔟 ^ (-e) ≤ 1 / 4 := by
    intro c e he
    have h := (tendsto_rpow_neg_atTop he).const_mul c
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim 1 hbj, hlim (restart_wtConst b) hbj,
    hlim (restart_wtConst b * 2) hab, hlim 1 hbc] with 𝔟 h𝔟 hξ hMξ hMξa ht
  intro l _ dpre d h₀ h₁ hm hβ hy hν A Ab aEnd s₀ s δ ζ τ 𝔪 DS j₀ hJ hA hδ hζ0 hζ hζτ hq hτq
    hrow hfour h𝔪 h64
  have h𝔟0 : 0 < 𝔟 := zero_lt_one.trans_le h𝔟
  rw [one_mul] at hξ ht
  have ht' : tStar 𝔟 ≤ 1 / 4 := ht
  have ht0 : 0 ≤ tStar 𝔟 := Real.rpow_nonneg h𝔟0.le _
  set q₀ : ℝ := aEnd * kwExp / (1600 * Ab) with hq₀def
  have hq₀ : 0 ≤ q₀ / 4 := (Real.rpow_nonneg (mul_nonneg hδ.le hζ0.le) b).trans hq
  have hq₀0 : 0 ≤ q₀ := by linarith
  obtain ⟨hW1, hW2⟩ := hJ q₀ hq₀0 le_rfl
  have hbounds : ∀ x, 3 / 4 ≤ dpre.y x ∧ dpre.y x ≤ 5 / 4 ∧ 7 / 16 ≤ d.y x ∧ d.y x ≤ 2 := by
    intro x
    obtain ⟨h1, h2⟩ := abs_le.1 (hy x)
    have hy0 : (0 : ℝ) ≤ dpre.y x := by linarith
    have h3 : |d.y x - dpre.y x| ≤ 5 / 16 := by
      have h4 := Complex.abs_im_le_norm (d.ν x - dpre.ν x)
      rw [Complex.sub_im] at h4
      refine (h4.trans (hν x)).trans ?_
      rw [abs_of_nonneg hy0]
      calc dpre.y x * tStar 𝔟 ≤ 5 / 4 * (1 / 4) :=
            mul_le_mul (by linarith) ht' ht0 (by norm_num)
        _ = 5 / 16 := by norm_num
    obtain ⟨h5, h6⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hh : d.h = dpre.h := by rw [RespData.h, RespData.h, hm, hβ]
  have hmass : ∀ x, dpre.mass x ≤ 16 * d.mass x := by
    intro x
    obtain ⟨h1, h2, h3, -⟩ := hbounds x
    have hh0 : 0 ≤ dpre.h := (div_pos h₀.1 h₀.2.1).le
    have h4 : dpre.y x ^ 2 ≤ 16 * d.y x ^ 2 := by nlinarith
    rw [RespData.mass, RespData.mass, hh, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h4 hh0
  have hR : 0 < capLen 𝔟 s₀ s := zero_lt_one.trans_le (le_max_left _ _)
  have hτ : 0 ≤ τ := by
    have := Real.rpow_nonneg hζ0.le b
    linarith
  have hM0 := restart_wtConst_nonneg hb
  have hξ0 : 0 ≤ 𝔟 ^ (-bjExp) := Real.rpow_nonneg h𝔟0.le _
  obtain ⟨⟨t₁, t₂, h12, ht₁, -, hY⟩, -⟩ := hW1
  obtain ⟨-, h4, -⟩ := hW2
  have h2 : ∀ x, wNorm 2 dpre.mass
      (setWeight dpre q₀ b (capLen 𝔟 s₀ s) {x} *ᵥ (colY d x - colY dpre x)) ≤ 𝔟 ^ (-bjExp) :=
    fun x => (hY x).trans (by linarith)
  refine restart_state h₀ h₁ hm hβ (fun x => (hbounds x).2.2.2) hmass hR hδ hζ0 hζ hb hζτ
    (q := q₀) (M := restart_wtConst b) (ξ := 𝔟 ^ (-bjExp)) (A := A s)
    (hq.trans (by linarith)) hM0 (fun x z => ?_) (hξ.trans (by norm_num)) hMξ (fun hj => ?_) h2
    (fun _ => h4) hrow hfour h𝔪 h64
  · exact restart_rowWt_le_exp (mul_nonneg hδ.le hζ0.le) hb hq hτq
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hR.le)
  · have h5 : 𝔟 ^ (-bjExp) * A s ≤ 𝔟 ^ (-bjExp) * (2 * 𝔟 ^ aExp) :=
      mul_le_mul_of_nonneg_left (hA hj) hξ0
    have h6 : 𝔟 ^ (-bjExp) * 𝔟 ^ aExp = 𝔟 ^ (-(bjExp - aExp)) := by
      rw [← Real.rpow_add h𝔟0]
      ring_nf
    refine (mul_le_mul_of_nonneg_left h5 hM0).trans (le_of_eq_of_le ?_ hMξa)
    rw [← h6]
    ring

end Anderson2D.Stage
