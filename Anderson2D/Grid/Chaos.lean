module

public import Anderson2D.Grid.Tools
public import Anderson2D.Grid.Dilation
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Independence.Integration

/-!
# Second-order chaos, step ball and cubic sum on the grid

The increment of the native diagonal over one step, the step variance against the remaining
variance, and three maximal bounds along the grid: a second-order Gaussian chaos with
predictable matrices, the step ball, and the cubic sum of the steps.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace Anderson2D.Grid

/-! ### Absolute moments of the standard Gaussian -/

/-- `E|g|^q = (1/2)^{-(q+1)/2} Γ((q+1)/2)/√(2π)` for a standard Gaussian `g` and `q > -1`. -/
private theorem chaos_gauss_abs_rpow {q : ℝ} (hq : -1 < q) :
    ∫ x, |x| ^ q ∂(gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (2 * ((1 / 2 : ℝ) ^ (-(q + 1) / 2) * (1 / 2) * Real.Gamma ((q + 1) / 2))) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| ^ q =
      (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (y ^ q * Real.exp (-(1 / 2) * y ^ (2 : ℝ)))) |x| := by
    intro x
    simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero,
      Real.rpow_two, sq_abs]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [integral_congr_ae (ae_of_all _ h1), integral_comp_abs (f := fun y : ℝ =>
    (Real.sqrt (2 * Real.pi))⁻¹ * (y ^ q * Real.exp (-(1 / 2) * y ^ (2 : ℝ))))]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos hq (by norm_num)]
  ring

/-- `(1/2)^{-a} = 2^a`. -/
private theorem chaos_half_rpow_neg (a : ℝ) : (1 / 2 : ℝ) ^ (-a) = 2 ^ a := by
  rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]

/-- `√(2π) = √2 √π`. -/
private theorem chaos_sqrt_two_pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
  Real.sqrt_mul (by norm_num) _

/-- The second moment of a standard Gaussian is `1`. -/
private theorem chaos_gauss_sq : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := chaos_gauss_abs_rpow (q := 2) (by norm_num)
  have he : ∀ x : ℝ, |x| ^ (2 : ℝ) = x ^ 2 := fun x => by rw [Real.rpow_two, sq_abs]
  simp_rw [he] at h
  rw [h, show -((2 : ℝ) + 1) / 2 = -(3 / 2) by norm_num, chaos_half_rpow_neg,
    show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, chaos_sqrt_two_pi]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- The fourth moment of a standard Gaussian is `3`. -/
private theorem chaos_gauss_four : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := chaos_gauss_abs_rpow (q := 4) (by norm_num)
  have he : ∀ x : ℝ, |x| ^ (4 : ℝ) = x ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  simp_rw [he] at h
  rw [h, show -((4 : ℝ) + 1) / 2 = -(5 / 2) by norm_num, chaos_half_rpow_neg,
    show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_two,
    ← Real.sqrt_eq_rpow, chaos_sqrt_two_pi]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  ring

/-- The third absolute moment of a standard Gaussian is `2√(2/π)`. -/
private theorem chaos_gauss_abs_cube :
    ∫ x, |x| ^ 3 ∂(gaussianReal 0 1) = 2 * Real.sqrt (2 / Real.pi) := by
  have h := chaos_gauss_abs_rpow (q := 3) (by norm_num)
  have he : ∀ x : ℝ, |x| ^ (3 : ℝ) = |x| ^ 3 := fun x => by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp_rw [he] at h
  rw [h, show -((3 : ℝ) + 1) / 2 = -2 by norm_num, chaos_half_rpow_neg,
    show ((3 : ℝ) + 1) / 2 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    Real.rpow_two, chaos_sqrt_two_pi,
    Real.sqrt_div' _ Real.pi_pos.le]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  nlinarith [h22]

/-! ### Elementary bounds -/

/-- `e^{-x} ≤ 1 − x + x²/2` for `x ≥ 0`. -/
private theorem chaos_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

/-- `v^{3/2} = v√v` for `v ≥ 0`. -/
private theorem chaos_rpow_three_halves {v : ℝ} (hv : 0 ≤ v) :
    v ^ (3 / 2 : ℝ) = v * Real.sqrt v := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hv (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- `(√v)³ ≤ v^{3/2}` for every real `v` (both sides vanish for `v < 0`). -/
private theorem chaos_sqrt_cube_le (v : ℝ) : Real.sqrt v ^ 3 ≤ v ^ (3 / 2 : ℝ) := by
  rcases le_or_gt 0 v with hv | hv
  · rw [chaos_rpow_three_halves hv, pow_succ, Real.sq_sqrt hv]
  · rw [Real.sqrt_eq_zero'.2 hv.le, Real.rpow_def_of_neg hv,
      show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two]
    norm_num

/-- `(√v)⁴ ≤ v²` for every real `v`. -/
private theorem chaos_sqrt_four_le (v : ℝ) : Real.sqrt v ^ 4 ≤ v ^ 2 := by
  rcases le_or_gt 0 v with hv | hv
  · rw [show Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 by ring, Real.sq_sqrt hv]
  · rw [Real.sqrt_eq_zero'.2 hv.le, zero_pow (by norm_num)]
    positivity

/-- The sup norm of a vector, raised to a power `p ≥ 1`, is at most the sum of the powers of the
absolute values of its coordinates. -/
private theorem chaos_norm_pow_le {ι : Type*} [Fintype ι] (f : ι → ℝ) {p : ℕ} (hp : p ≠ 0) :
    ‖f‖ ^ p ≤ ∑ y, |f y| ^ p := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim f 0, norm_zero, zero_pow hp]
    exact Finset.sum_nonneg fun y _ => by positivity
  · obtain ⟨y₀, hy₀⟩ := Finite.exists_max fun y => |f y|
    have hn : ‖f‖ ≤ |f y₀| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun y => by
        rw [Real.norm_eq_abs]; exact hy₀ y
    calc ‖f‖ ^ p ≤ |f y₀| ^ p := pow_le_pow_left₀ (norm_nonneg _) hn p
      _ ≤ ∑ y, |f y| ^ p :=
        Finset.single_le_sum (f := fun y => |f y| ^ p) (fun y _ => by positivity)
          (Finset.mem_univ y₀)

section Chaos

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The increment of the native diagonal over a step `k < n` is `√v_k g_k`. -/
theorem gridX_succ_sub (g : GridNodes n) (γ : ℝ) (k : ℕ) (hk : k < n)
    (ω : GridSpace ι n Ωs) :
    gridX g γ (k + 1) ω - gridX g γ k ω = fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y := by
  funext y
  simp only [Pi.sub_apply, gridX]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
  · simp [GridNodes.stepVarN, drawAt, hk]
  · intro j _ hj
    have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    by_cases h1 : (j : ℕ) < k
    · have h2 : (j : ℕ) < k + 1 := by omega
      simp [h1, h2]
    · have h2 : ¬(j : ℕ) < k + 1 := by omega
      simp [h1, h2]
  · simp

/-- The step variance against the remaining variance at the left node:
`0 ≤ β_kΔs_k − v_k ≤ β_kΔs_k²/2`, with `β_k = γe^{−s_k}` and `Δs_k = s_{k+1} − s_k`. -/
theorem stepVar_sub_le (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : Fin n) :
    0 ≤ remVar γ (g.time k.castSucc) * (g.time k.succ - g.time k.castSucc) - g.stepVar γ k ∧
      remVar γ (g.time k.castSucc) * (g.time k.succ - g.time k.castSucc) - g.stepVar γ k ≤
        remVar γ (g.time k.castSucc) * (g.time k.succ - g.time k.castSucc) ^ 2 / 2 := by
  set s := g.time k.castSucc
  set Δ := g.time k.succ - g.time k.castSucc with hΔ
  have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : g.stepVar γ k = remVar γ s * (1 - Real.exp (-Δ)) := by
    simp only [GridNodes.stepVar, remVar, s, hΔ]
    rw [show -g.time k.succ = -g.time k.castSucc + -(g.time k.succ - g.time k.castSucc) by ring,
      Real.exp_add]
    ring
  rw [hv]
  have h1 : -Δ + 1 ≤ Real.exp (-Δ) := Real.add_one_le_exp _
  have h2 := chaos_exp_neg_le hΔ0
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]

/-- Facts on the step variances for `γ > 0`: they are nonnegative, at most `γδ_g`, and sum to at
most `γ`. -/
private theorem chaos_stepVar_facts (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ g.mesh ∧ (∀ j, 0 ≤ g.stepVarN γ j) ∧ (∀ j, g.stepVarN γ j ≤ γ * g.mesh) ∧
      ∑ j ∈ Finset.range n, g.stepVarN γ j ≤ γ := by
  have hΔ : ∀ k : Fin n, 0 ≤ g.time k.succ - g.time k.castSucc := fun k =>
    sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hmesh : 0 ≤ g.mesh := Real.iSup_nonneg hΔ
  have hle : ∀ k : Fin n, g.time k.succ - g.time k.castSucc ≤ g.mesh := fun k =>
    le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove k
  refine ⟨hmesh, fun j => ?_, fun j => ?_, ?_⟩
  · unfold GridNodes.stepVarN
    split_ifs with hj
    · unfold GridNodes.stepVar remVar
      exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (g.strictMono (Fin.castSucc_lt_succ (i := ⟨j, hj⟩))).le)) hγ.le)
    · exact le_rfl
  · unfold GridNodes.stepVarN
    split_ifs with hj
    · set k : Fin n := ⟨j, hj⟩
      have h := (stepVar_sub_le g hγ.le k).1
      have hs : 0 ≤ g.time k.castSucc := by
        rw [← g.time_zero]; exact g.strictMono.monotone (Fin.zero_le _)
      have he : Real.exp (-g.time k.castSucc) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h3 : remVar γ (g.time k.castSucc) * (g.time k.succ - g.time k.castSucc) ≤
          γ * g.mesh := by
        unfold remVar
        calc γ * Real.exp (-g.time k.castSucc) * (g.time k.succ - g.time k.castSucc)
            ≤ γ * 1 * g.mesh := by
              gcongr
              · exact hΔ k
              · exact hle k
          _ = γ * g.mesh := by ring
      linarith
    · exact mul_nonneg hγ.le hmesh
  · set f : ℕ → ℝ := fun i => if h : i < n + 1 then remVar γ (g.time ⟨i, h⟩) else 0 with hf
    have hstep : ∀ j ∈ Finset.range n, g.stepVarN γ j = f j - f (j + 1) := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      simp only [GridNodes.stepVarN, GridNodes.stepVar, hf, dite_eq_left hj',
        dite_eq_left (by omega : j < n + 1),
        dite_eq_left (by omega : j + 1 < n + 1)]
      rfl
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub']
    have h0 : f 0 = γ := by
      simp only [hf, dite_eq_left (Nat.succ_pos n)]
      rw [show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 from rfl, g.time_zero, remVar, neg_zero,
        Real.exp_zero, mul_one]
    have hn : 0 ≤ f n := by
      simp only [hf, dite_eq_left (Nat.lt_succ_self n)]
      exact mul_nonneg hγ.le (Real.exp_pos _).le
    linarith

/-- `∑_k v_k² ≤ γ²δ_g` and `∑_k v_k^{3/2} ≤ γ^{3/2}√δ_g`. -/
theorem stepVar_sum_pow_le (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) :
    ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 ≤ γ ^ 2 * g.mesh ∧
      ∑ j ∈ Finset.range n, g.stepVarN γ j ^ (3 / 2 : ℝ) ≤
        γ ^ (3 / 2 : ℝ) * Real.sqrt g.mesh := by
  obtain ⟨hmesh, hv0, hvle, hsum⟩ := chaos_stepVar_facts g hγ
  have hm : 0 ≤ γ * g.mesh := mul_nonneg hγ.le hmesh
  constructor
  · calc ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2
        ≤ ∑ j ∈ Finset.range n, g.stepVarN γ j * (γ * g.mesh) :=
          Finset.sum_le_sum fun j _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_left (hvle j) (hv0 j)
      _ = (∑ j ∈ Finset.range n, g.stepVarN γ j) * (γ * g.mesh) := (Finset.sum_mul ..).symm
      _ ≤ γ * (γ * g.mesh) := mul_le_mul_of_nonneg_right hsum hm
      _ = γ ^ 2 * g.mesh := by ring
  · calc ∑ j ∈ Finset.range n, g.stepVarN γ j ^ (3 / 2 : ℝ)
        = ∑ j ∈ Finset.range n, g.stepVarN γ j * Real.sqrt (g.stepVarN γ j) :=
          Finset.sum_congr rfl fun j _ => chaos_rpow_three_halves (hv0 j)
      _ ≤ ∑ j ∈ Finset.range n, g.stepVarN γ j * Real.sqrt (γ * g.mesh) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hvle j)) (hv0 j)
      _ = (∑ j ∈ Finset.range n, g.stepVarN γ j) * Real.sqrt (γ * g.mesh) :=
          (Finset.sum_mul ..).symm
      _ ≤ γ * Real.sqrt (γ * g.mesh) :=
          mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)
      _ = γ ^ (3 / 2 : ℝ) * Real.sqrt g.mesh := by
          rw [chaos_rpow_three_halves hγ.le, Real.sqrt_mul hγ.le]
          ring

/-! ### The draws of the grid -/

omit [Fintype ι] in
/-- The draw of step `i` is measurable for the past at every node after `i`. -/
private theorem chaos_drawAt_past {i j : ℕ} (hij : i < j) :
    Measurable[gridPast j] (fun ω : GridSpace ι n Ωs => drawAt ω i) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast j
  by_cases h : i < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨i, h⟩ : Fin n) hij le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

omit [Fintype ι] in
/-- The draw of step `j` is measurable for the future after node `j`. -/
private theorem chaos_drawAt_future (j : ℕ) :
    Measurable[gridFuture j] (fun ω : GridSpace ι n Ωs => drawAt ω j) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridFuture j
  by_cases h : j < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le (⟨j, h⟩ : Fin n) le_rfl le_rfl)))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

omit [Fintype ι] in
/-- The draw of step `j` is measurable. -/
private theorem chaos_drawAt_measurable (j : ℕ) :
    Measurable (fun ω : GridSpace ι n Ωs => drawAt ω j) := by
  by_cases h : j < n
  · simp only [drawAt, dite_eq_left h]
    exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

omit [Fintype ι] in
/-- The centered product `w_aw_b − δ_ab` of two coordinates of the draw of step `j` is measurable
for the future after node `j` and for the past at node `j + 1`. -/
private theorem chaos_u_measurable [DecidableEq ι] (j : ℕ) (a b : ι) :
    Measurable[gridFuture j] (fun ω : GridSpace ι n Ωs =>
      drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) ∧
    Measurable[gridPast (j + 1)] (fun ω : GridSpace ι n Ωs =>
      drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) := by
  constructor
  · let _ : MeasurableSpace (GridSpace ι n Ωs) := gridFuture j
    have h := chaos_drawAt_future (ι := ι) (n := n) (Ωs := Ωs) j
    exact (((measurable_pi_apply a).comp h).mul ((measurable_pi_apply b).comp h)).sub
      measurable_const
  · let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (j + 1)
    have h := chaos_drawAt_past (ι := ι) (n := n) (Ωs := Ωs) (Nat.lt_succ_self j)
    exact (((measurable_pi_apply a).comp h).mul ((measurable_pi_apply b).comp h)).sub
      measurable_const

/-- The quadratic form minus the trace, entrywise: `wᵀMw − tr M = ∑_{a,b} M_ab(w_aw_b − δ_ab)`. -/
private theorem chaos_quad_eq [DecidableEq ι] (M : Matrix ι ι ℝ) (w : ι → ℝ) :
    w ⬝ᵥ (M *ᵥ w) - Matrix.trace M =
      ∑ a, ∑ b, M a b * (w a * w b - if a = b then 1 else 0) := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

section Laws

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- The grid law is a probability measure. -/
private theorem chaos_isProb : IsProbabilityMeasure (gridMeasure (ι := ι) (n := n) P) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  unfold gridMeasure; infer_instance

/-- The draw of a step `j < n` has the standard Gaussian law on `ℝ^ι`. -/
private theorem chaos_draw_mp {j : ℕ} (hj : j < n) :
    MeasurePreserving (fun ω : GridSpace ι n Ωs => drawAt ω j) (gridMeasure P) (stdGauss ι) := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have h : (fun ω : GridSpace ι n Ωs => drawAt ω j) = fun ω => ω.2.1 ⟨j, hj⟩ := by
    funext ω; simp only [drawAt, dite_eq_left hj]
  rw [h]
  exact (measurePreserving_eval (fun _ : Fin n => stdGauss ι) ⟨j, hj⟩).comp
    (measurePreserving_fst.comp measurePreserving_snd)

/-- A coordinate of the draw of a step `j < n` is a standard Gaussian. -/
private theorem chaos_coord_mp {j : ℕ} (hj : j < n) (a : ι) :
    MeasurePreserving (fun ω : GridSpace ι n Ωs => drawAt ω j a) (gridMeasure P)
      (gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) a).comp (chaos_draw_mp P hj)

/-- Expectations of a continuous function of a coordinate of the draw of a step `j < n`. -/
private theorem chaos_coord_integral {j : ℕ} (hj : j < n) (a : ι) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ ω, f (drawAt ω j a) ∂(gridMeasure P) = ∫ x, f x ∂(gaussianReal 0 1) := by
  have h := integral_map (μ := gridMeasure (ι := ι) P)
    (chaos_coord_mp P hj a).measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [(chaos_coord_mp P hj a).map_eq] at h
  exact h.symm

/-- Integrability of a continuous function of a coordinate of the draw of a step `j < n`. -/
private theorem chaos_coord_integrable {j : ℕ} (hj : j < n) (a : ι) {f : ℝ → ℝ}
    (hf : Continuous f) (hi : Integrable f (gaussianReal 0 1)) :
    Integrable (fun ω => f (drawAt ω j a)) (gridMeasure P) :=
  ((chaos_coord_mp P hj a).integrable_comp hf.aestronglyMeasurable).2 hi

/-- `x ↦ |x|^p` is integrable for the standard Gaussian law. -/
private theorem chaos_gauss_integrable_abs_pow (p : ℕ) :
    Integrable (fun x : ℝ => |x| ^ p) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp; simp
  · have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((p : ℕ) : ENNReal)
      (by simp)).integrable_norm_pow
      hp.ne'
    simpa [Real.norm_eq_abs] using h

/-- `x ↦ x^p` is integrable for the standard Gaussian law. -/
private theorem chaos_gauss_integrable_pow (p : ℕ) :
    Integrable (fun x : ℝ => x ^ p) (gaussianReal 0 1) := by
  refine (chaos_gauss_integrable_abs_pow p).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]

/-- The natural powers of the coordinates of every draw are integrable. -/
private theorem chaos_pow_integrable (p : ℕ) (j : ℕ) (a : ι) :
    Integrable (fun ω : GridSpace ι n Ωs => drawAt ω j a ^ p) (gridMeasure P) := by
  have := chaos_isProb (ι := ι) P
  by_cases hj : j < n
  · exact chaos_coord_integrable P hj a (continuous_pow p) (chaos_gauss_integrable_pow p)
  · simp only [drawAt, dite_eq_right hj, Pi.zero_apply]
    exact integrable_const _

/-- The product of two coordinates of a draw is integrable. -/
private theorem chaos_prod_integrable (j : ℕ) (a b : ι) :
    Integrable (fun ω : GridSpace ι n Ωs => drawAt ω j a * drawAt ω j b) (gridMeasure P) := by
  have hm := chaos_drawAt_measurable (ι := ι) (n := n) (Ωs := Ωs) j
  refine ((chaos_pow_integrable P 2 j a).add (chaos_pow_integrable P 2 j b)).mono'
    (((measurable_pi_apply a).comp hm).mul ((measurable_pi_apply b).comp hm)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_mul]
  nlinarith [sq_nonneg (|drawAt ω j a| - |drawAt ω j b|), sq_abs (drawAt ω j a),
    sq_abs (drawAt ω j b)]

/-- `E[w_aw_b] = δ_ab` for the coordinates of the draw of a step `j < n`. -/
private theorem chaos_u_integral [DecidableEq ι] {j : ℕ} (hj : j < n) (a b : ι) :
    ∫ ω, (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) ∂(gridMeasure P) = 0 := by
  have := chaos_isProb (ι := ι) P
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hab : ∫ ω, drawAt ω j a * drawAt ω j b ∂(gridMeasure P) = if a = b then 1 else 0 := by
    split_ifs with h
    · subst h
      have h2 := chaos_coord_integral P hj a (f := fun x => x ^ 2) (continuous_pow 2)
      simp only [← sq]
      rw [h2, chaos_gauss_sq]
    · have h1 := integral_map (μ := gridMeasure (ι := ι) P)
        (chaos_draw_mp P hj).measurable.aemeasurable
        (f := fun x : ι → ℝ => x a * x b) (by fun_prop)
      rw [(chaos_draw_mp P hj).map_eq] at h1
      rw [← h1]
      have hind : iIndepFun (fun i (x : ι → ℝ) => x i) (stdGauss ι) :=
        iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x)
          fun _ => aemeasurable_id
      have h3 := IndepFun.integral_mul_eq_mul_integral (hind.indepFun h)
        (measurable_pi_apply a).aestronglyMeasurable (measurable_pi_apply b).aestronglyMeasurable
      have h4 : ∀ i, ∫ x : ι → ℝ, x i ∂(stdGauss ι) = 0 := fun i => by
        have hmp : MeasurePreserving (fun x : ι → ℝ => x i) (stdGauss ι) (gaussianReal 0 1) :=
          measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
        have h5 := integral_map (μ := stdGauss ι) hmp.measurable.aemeasurable (f := id)
          aestronglyMeasurable_id
        rw [hmp.map_eq] at h5
        simpa [integral_id_gaussianReal] using h5.symm
      simp only [Pi.mul_apply] at h3
      rw [h3, h4, zero_mul]
  rw [integral_sub (chaos_prod_integrable P j a b) (integrable_const _), hab, integral_const,
    probReal_univ, one_smul, sub_self]

/-- The centered products `w_aw_b − δ_ab` of the coordinates of a draw are square integrable. -/
private theorem chaos_u_memLp [DecidableEq ι] (j : ℕ) (a b : ι) :
    MemLp (fun ω : GridSpace ι n Ωs => drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) 2
      (gridMeasure P) := by
  have := chaos_isProb (ι := ι) P
  have hm := ((chaos_u_measurable (ι := ι) (n := n) (Ωs := Ωs) j a b).2).mono (gridPast_le _)
    le_rfl
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine (((chaos_pow_integrable P 4 j a).add (chaos_pow_integrable P 4 j b)).add
    (integrable_const (2 : ℝ))).mono' (hm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (sq_nonneg _)]
  set x := drawAt ω j a
  set y := drawAt ω j b
  split_ifs
  · nlinarith [sq_nonneg (x * y + 1), sq_nonneg (x ^ 2 - y ^ 2)]
  · nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

/-- `E(w_aw_b − δ_ab)² ≤ 3` for the coordinates of the draw of a step `j < n`. -/
private theorem chaos_u_sq_le [DecidableEq ι] {j : ℕ} (hj : j < n) (a b : ι) :
    ∫ ω, (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) ^ 2 ∂(gridMeasure P) ≤ 3 := by
  have := chaos_isProb (ι := ι) P
  split_ifs with hab
  · subst hab
    have h := chaos_coord_integral P hj a (f := fun x => (x * x - 1) ^ 2) (by fun_prop)
    rw [h]
    have he : (fun x : ℝ => (x * x - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by
      funext x; ring
    rw [he, integral_add (f := fun x : ℝ => x ^ 4 - 2 * x ^ 2) (g := fun _ => (1 : ℝ))
        ((chaos_gauss_integrable_pow 4).sub ((chaos_gauss_integrable_pow 2).const_mul 2))
        (integrable_const _),
      integral_sub (f := fun x : ℝ => x ^ 4) (g := fun x => 2 * x ^ 2)
        (chaos_gauss_integrable_pow 4) ((chaos_gauss_integrable_pow 2).const_mul 2),
      integral_const_mul, chaos_gauss_four, chaos_gauss_sq, integral_const, probReal_univ,
      one_smul]
    norm_num
  · have hi := ((chaos_pow_integrable P 4 j a).add (chaos_pow_integrable P 4 j b)).div_const 2
    calc ∫ ω, (drawAt ω j a * drawAt ω j b - 0) ^ 2 ∂(gridMeasure P)
        ≤ ∫ ω, (drawAt ω j a ^ 4 + drawAt ω j b ^ 4) / 2 ∂(gridMeasure P) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hi
            (ae_of_all _ fun ω => ?_)
          simp only [sub_zero]
          nlinarith [sq_nonneg (drawAt ω j a ^ 2 - drawAt ω j b ^ 2)]
      _ = 3 := by
          rw [integral_div, integral_add (chaos_pow_integrable P 4 j a)
            (chaos_pow_integrable P 4 j b)]
          rw [chaos_coord_integral P hj a (f := fun x => x ^ 4) (continuous_pow 4),
            chaos_coord_integral P hj b (f := fun x => x ^ 4) (continuous_pow 4),
            chaos_gauss_four]
          norm_num

variable (H : ℕ → GridSpace ι n Ωs → Matrix ι ι ℝ) (hHm : ∀ j, Measurable[gridPast j] (H j))
  {h : ℝ} (hcap : ∀ j ω a b, |H j ω a b| ≤ h)

include hHm in
/-- The chaos increment `∑_{a,b} H_{j,ab}(w_aw_b − δ_ab)` of step `j` is measurable for the past
at every node after `j`. -/
private theorem chaos_D_past [DecidableEq ι] {j m : ℕ} (hjm : j < m) :
    Measurable[gridPast m] (fun ω : GridSpace ι n Ωs => ∑ a, ∑ b,
      H j ω a b * (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast m
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  have hH : Measurable[gridPast m] (H j) := (hHm j).mono (gridPast_mono hjm.le) le_rfl
  have hu := ((chaos_u_measurable (ι := ι) (n := n) (Ωs := Ωs) j a b).2).mono
    (gridPast_mono (Nat.succ_le_of_lt hjm)) le_rfl
  exact hH.eval_matrix.mul hu

include hHm hcap in
/-- The chaos increment of step `j` is square integrable. -/
private theorem chaos_D_memLp [DecidableEq ι] (j : ℕ) :
    MemLp (fun ω : GridSpace ι n Ωs => ∑ a, ∑ b,
      H j ω a b * (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)) 2 (gridMeasure P) := by
  have := chaos_isProb (ι := ι) P
  refine memLp_finsetSum _ fun a _ => memLp_finsetSum _ fun b _ => ?_
  have hH : Measurable (fun ω => H j ω a b) :=
    ((hHm j).mono (gridPast_le j) le_rfl).eval_matrix
  have hu := chaos_u_memLp P j a b
  refine (hu.const_mul h).of_le (hH.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  have h0 : 0 ≤ h := (abs_nonneg _).trans (hcap j ω a b)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (hcap j ω a b) (abs_nonneg _)

include hHm hcap in
/-- Orthogonality: the chaos increment of a step `j < n` is orthogonal to every square
integrable function measurable for the past at node `j`. -/
private theorem chaos_orth [DecidableEq ι] {j : ℕ} (hj : j < n) {F : GridSpace ι n Ωs → ℝ}
    (hF : Measurable[gridPast j] F) (hF2 : MemLp F 2 (gridMeasure P)) :
    ∫ ω, F ω * ∑ a, ∑ b,
      H j ω a b * (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) ∂(gridMeasure P) = 0 := by
  have := chaos_isProb (ι := ι) P
  have hFH : ∀ a b, Measurable[gridPast j] (fun ω => F ω * H j ω a b) := fun a b => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast j
    exact hF.mul (hHm j).eval_matrix
  have hFH2 : ∀ a b, MemLp (fun ω => F ω * H j ω a b) 2 (gridMeasure P) := fun a b => by
    have hm := (hFH a b).mono (gridPast_le j) le_rfl
    refine (hF2.const_mul h).of_le hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h0 : 0 ≤ h := (abs_nonneg _).trans (hcap j ω a b)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    rw [mul_comm h]
    exact mul_le_mul_of_nonneg_left (hcap j ω a b) (abs_nonneg _)
  have hint : ∀ a b, Integrable (fun ω => (F ω * H j ω a b) *
      (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)) (gridMeasure P) := fun a b =>
    (hFH2 a b).integrable_mul (chaos_u_memLp P j a b)
  have heq : (fun ω => F ω * ∑ a, ∑ b,
      H j ω a b * (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)) =
      fun ω => ∑ a, ∑ b, (F ω * H j ω a b) *
        (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) := by
    funext ω
    simp only [Finset.mul_sum, mul_assoc]
  rw [heq, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hind : IndepFun (fun ω => F ω * H j ω a b)
      (fun ω => drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) (gridMeasure P) :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (gridFuture_indep P j) (chaos_u_measurable j a b).1.comap_le) (hFH a b).comap_le)
  have h1 := IndepFun.integral_mul_eq_mul_integral hind
    ((hFH a b).mono (gridPast_le j) le_rfl).aestronglyMeasurable
    (chaos_u_memLp P j a b).aestronglyMeasurable
  simp only [Pi.mul_apply] at h1
  rw [h1, chaos_u_integral P hj a b, mul_zero]

include hHm hcap in
/-- The second moment of the chaos increment of a step `j < n` is at most `3|ι|⁴h²`. -/
private theorem chaos_D_sq_le [DecidableEq ι] {j : ℕ} (hj : j < n) :
    ∫ ω, (∑ a, ∑ b, H j ω a b * (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)) ^ 2
        ∂(gridMeasure P) ≤ 3 * (Fintype.card ι : ℝ) ^ 4 * h ^ 2 := by
  have := chaos_isProb (ι := ι) P
  set c : ℝ := (Fintype.card ι : ℝ) ^ 2 * h ^ 2
  have hu2 : ∀ a b : ι, Integrable (fun ω : GridSpace ι n Ωs => (drawAt ω j a * drawAt ω j b -
      if a = b then 1 else 0) ^ 2) (gridMeasure P) := fun a b =>
    (chaos_u_memLp P j a b).integrable_sq
  have hpath : ∀ ω, (∑ a, ∑ b, H j ω a b *
      (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)) ^ 2 ≤
      c * ∑ a, ∑ b, (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) ^ 2 := fun ω => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : ι × ι => H j ω p.1 p.2)
      (fun p : ι × ι => drawAt ω j p.1 * drawAt ω j p.2 - if p.1 = p.2 then 1 else 0)
    rw [Fintype.sum_prod_type' (fun a b => H j ω a b *
        (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)),
      Fintype.sum_prod_type' (fun a b => H j ω a b ^ 2),
      Fintype.sum_prod_type' (fun a b =>
        (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) ^ 2)] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _))
    calc ∑ a, ∑ b, H j ω a b ^ 2 ≤ ∑ _a : ι, ∑ _b : ι, h ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcap j ω a b) 2
      _ = c := by simp [c, Finset.card_univ]; ring
  have hc0 : 0 ≤ c := by positivity
  calc ∫ ω, (∑ a, ∑ b, H j ω a b * (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0)) ^ 2
        ∂(gridMeasure P)
      ≤ ∫ ω, c * ∑ a, ∑ b, (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) ^ 2
        ∂(gridMeasure P) :=
        integral_mono (chaos_D_memLp P H hHm hcap j).integrable_sq
          ((integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
            hu2 a b).const_mul c)
          hpath
    _ = c * ∑ a, ∑ b, ∫ ω, (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) ^ 2
        ∂(gridMeasure P) := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
          hu2 a b]
        congr 1
        exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hu2 a b
    _ ≤ c * ∑ _a : ι, ∑ _b : ι, (3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          chaos_u_sq_le P hj a b) hc0
    _ = 3 * (Fintype.card ι : ℝ) ^ 4 * h ^ 2 := by simp [c, Finset.card_univ]; ring

end Laws

/-- Second-order Gaussian chaos with predictable real matrices whose entries are at most `h`:
the maximum over the nodes of `|∑_{j<k} v_j(g_jᵀH_jg_j − tr H_j)|` reaches `r` with probability
at most `12|ι|⁴h²(∑_j v_j²)/r²`. -/
theorem grid_quadChaos (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ h r : ℝ} (hr : 0 < r)
    (H : ℕ → GridSpace ι n Ωs → Matrix ι ι ℝ) (hHm : ∀ j, Measurable[gridPast j] (H j))
    (hcap : ∀ j ω a b, |H j ω a b| ≤ h) :
    (gridMeasure P).real {ω : GridSpace ι n Ωs | ∃ k ≤ n, r ≤ |∑ j ∈ Finset.range k,
        g.stepVarN γ j *
        (drawAt ω j ⬝ᵥ (H j ω *ᵥ drawAt ω j) - Matrix.trace (H j ω))|} ≤
      12 * (Fintype.card ι : ℝ) ^ 4 * h ^ 2 *
        (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r ^ 2 := by
  classical
  have hP := chaos_isProb (ι := ι) P
  set C : ℝ := 3 * (Fintype.card ι : ℝ) ^ 4 * h ^ 2 with hC
  set D : ℕ → GridSpace ι n Ωs → ℝ := fun j ω => ∑ a, ∑ b,
    H j ω a b * (drawAt ω j a * drawAt ω j b - if a = b then 1 else 0) with hD
  set S : ℕ → GridSpace ι n Ωs → ℝ := fun k ω =>
    ∑ j ∈ Finset.range k, g.stepVarN γ j * D j ω with hS
  have hDm : ∀ j, MemLp (D j) 2 (gridMeasure P) := fun j => chaos_D_memLp P H hHm hcap j
  have hSm : ∀ k, Measurable[gridPast k] (S k) := fun k => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact Finset.measurable_sum _ fun j hj =>
      (chaos_D_past H hHm (Finset.mem_range.1 hj)).const_mul _
  have hSL : ∀ k, MemLp (S k) 2 (gridMeasure P) := fun k =>
    memLp_finsetSum _ fun j _ => (hDm j).const_mul _
  have hSsucc : ∀ k, (fun ω => S (k + 1) ω - S k ω) = fun ω => g.stepVarN γ k * D k ω := fun k => by
    funext ω
    simp only [hS, Finset.sum_range_succ, add_sub_cancel_left]
  -- the martingale property
  have hmart : ∀ j, (gridMeasure P)[fun ω => S (j + 1) ω - S j ω | gridPast (0 + j)]
      =ᵐ[gridMeasure P] 0 := by
    intro j
    rw [zero_add, hSsucc]
    by_cases hj : j < n
    · have h0 : (0 : GridSpace ι n Ωs → ℝ) =ᵐ[gridMeasure P] (gridMeasure P)[D j | gridPast j] := by
        refine ae_eq_condExp_of_forall_setIntegral_eq (gridPast_le j)
          ((hDm j).integrable one_le_two)
          (fun s _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero
        have hs' : MeasurableSet s := gridPast_le j s hs
        have hF : Measurable[gridPast j] (s.indicator fun _ => (1 : ℝ)) := by
          let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast j
          exact measurable_const.indicator hs
        have hF2 : MemLp (s.indicator fun _ => (1 : ℝ)) 2 (gridMeasure P) :=
          (memLp_const (1 : ℝ)).indicator hs'.nullMeasurableSet
        have h1 := chaos_orth P H hHm hcap hj hF hF2
        simp only [Pi.zero_apply, integral_zero]
        rw [← integral_indicator hs', ← h1]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        by_cases hω : ω ∈ s
        · simp [hω, hD]
        · simp [hω]
      have h2 := condExp_smul (μ := gridMeasure P) (g.stepVarN γ j) (D j) (gridPast j)
      have h3 : (fun ω => g.stepVarN γ j * D j ω) = g.stepVarN γ j • D j := by
        funext ω; simp
      rw [h3]
      refine h2.trans ?_
      filter_upwards [h0] with ω hω
      simp [← hω]
    · have hv : g.stepVarN γ j = 0 := by simp [GridNodes.stepVarN, hj]
      have : (fun ω => g.stepVarN γ j * D j ω) = (0 : GridSpace ι n Ωs → ℝ) := by
        funext ω; simp [hv]
      rw [this, condExp_zero]
  -- the second moment of the sum at the last node
  have hsecond : ∀ k ≤ n, ∫ ω, S k ω ^ 2 ∂(gridMeasure P) ≤
      C * ∑ j ∈ Finset.range k, g.stepVarN γ j ^ 2 := by
    intro k
    induction k with
    | zero => intro _; simp [hS]
    | succ k ih =>
      intro hk
      have hkn : k < n := hk
      have hexp : (fun ω => S (k + 1) ω ^ 2) = fun ω => S k ω ^ 2 +
          (2 * g.stepVarN γ k * (S k ω * D k ω) + g.stepVarN γ k ^ 2 * D k ω ^ 2) := by
        funext ω
        simp only [hS, Finset.sum_range_succ]
        ring
      have hi1 := (hSL k).integrable_sq
      have hi2 : Integrable (fun ω => S k ω * D k ω) (gridMeasure P) :=
        (hSL k).integrable_mul (hDm k)
      have hi3 := (hDm k).integrable_sq
      have horth : ∫ ω, S k ω * D k ω ∂(gridMeasure P) = 0 :=
        chaos_orth P H hHm hcap hkn (hSm k) (hSL k)
      have hD2 : ∫ ω, D k ω ^ 2 ∂(gridMeasure P) ≤ C := chaos_D_sq_le P H hHm hcap hkn
      have hi23 : Integrable (fun ω => 2 * g.stepVarN γ k * (S k ω * D k ω) +
          g.stepVarN γ k ^ 2 * D k ω ^ 2) (gridMeasure P) :=
        (hi2.const_mul (2 * g.stepVarN γ k)).add (hi3.const_mul (g.stepVarN γ k ^ 2))
      rw [hexp, integral_add hi1 hi23,
        integral_add (hi2.const_mul (2 * g.stepVarN γ k)) (hi3.const_mul (g.stepVarN γ k ^ 2)),
        integral_const_mul, integral_const_mul]
      rw [horth, Finset.sum_range_succ, mul_zero, zero_add, mul_add]
      have := ih (Nat.le_of_lt hkn)
      have := mul_le_mul_of_nonneg_left hD2 (sq_nonneg (g.stepVarN γ k))
      nlinarith
  -- Doob's inequality
  have hdoob := grid_doobL2 P 0 n S (fun j => by rw [zero_add]; exact hSm j)
    (fun j => (hSL j).integrable_sq) hmart
  -- the maximum of the squares
  set M : GridSpace ι n Ωs → ℝ := fun ω => ⨆ j : Fin (n + 1), S j ω ^ 2 with hM
  have hbdd : ∀ ω, BddAbove (Set.range fun j : Fin (n + 1) => S j ω ^ 2) := fun ω =>
    (Set.finite_range _).bddAbove
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω => (sq_nonneg _).trans (le_ciSup (hbdd ω) 0)
  have hMint : Integrable M (gridMeasure P) := by
    refine (integrable_finsetSum (Finset.univ : Finset (Fin (n + 1)))
      fun j _ => (hSL (j : ℕ)).integrable_sq).mono'
      (Measurable.iSup fun j : Fin (n + 1) =>
        ((hSm j).mono (gridPast_le _) le_rfl).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hM0 ω)]
    exact ciSup_le fun j => Finset.single_le_sum (f := fun j : Fin (n + 1) => S j ω ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  -- the event
  have hsub : {ω : GridSpace ι n Ωs | ∃ k ≤ n, r ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
      (drawAt ω j ⬝ᵥ (H j ω *ᵥ drawAt ω j) - Matrix.trace (H j ω))|} ⊆
      {ω | r ^ 2 ≤ M ω} := by
    rintro ω ⟨k, hk, hrk⟩
    have he : ∑ j ∈ Finset.range k, g.stepVarN γ j *
        (drawAt ω j ⬝ᵥ (H j ω *ᵥ drawAt ω j) - Matrix.trace (H j ω)) = S k ω := by
      simp only [hS, hD, chaos_quad_eq]
    rw [he] at hrk
    change r ^ 2 ≤ ⨆ j : Fin (n + 1), S j ω ^ 2
    calc r ^ 2 ≤ |S k ω| ^ 2 := pow_le_pow_left₀ hr.le hrk 2
      _ = S (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ω ^ 2 := sq_abs _
      _ ≤ _ := le_ciSup (hbdd ω) ⟨k, Nat.lt_succ_of_le hk⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hM0) hMint (r ^ 2)
  have hmono := measureReal_mono (μ := gridMeasure P) hsub (measure_ne_top _ _)
  have hSn := hsecond n le_rfl
  have hr2 : 0 < r ^ 2 := by positivity
  rw [le_div_iff₀ hr2]
  have hdoob' : ∫ ω, M ω ∂(gridMeasure P) ≤ 4 * ∫ ω, S n ω ^ 2 ∂(gridMeasure P) := hdoob
  calc (gridMeasure P).real _ * r ^ 2 ≤ r ^ 2 * (gridMeasure P).real {ω | r ^ 2 ≤ M ω} := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmono hr2.le
    _ ≤ ∫ ω, M ω ∂(gridMeasure P) := hmarkov
    _ ≤ 4 * (C * ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) := hdoob'.trans (by linarith)
    _ = 12 * (Fintype.card ι : ℝ) ^ 4 * h ^ 2 * ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 := by
        rw [hC]; ring

/-- The step ball: when the mesh is at most `r/2`, some step `k < n` has
`‖X_{k+1} − X_k‖_∞ + Δs_k ≥ r` with probability at most `256|ι|(∑_k v_k²)/r⁴`. -/
theorem grid_stepBall (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (γ : ℝ) {r : ℝ} (hr : 0 < r) (hmesh : g.mesh ≤ r / 2) :
    (gridMeasure P).real {ω : GridSpace ι n Ωs | ∃ k : Fin n,
        r ≤ ‖gridX g γ ((k : ℕ) + 1) ω - gridX g γ k ω‖ +
          (g.time k.succ - g.time k.castSucc)} ≤
      256 * Fintype.card ι * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r ^ 4 := by
  have hP := chaos_isProb (ι := ι) P
  set Z : GridSpace ι n Ωs → ℝ := fun ω => ∑ j ∈ Finset.range n,
    Real.sqrt (g.stepVarN γ j) ^ 4 * ∑ y, drawAt ω j y ^ 4 with hZ
  have hZi : Integrable Z (gridMeasure P) := integrable_finsetSum _ fun j _ =>
    (integrable_finsetSum _ fun y _ => chaos_pow_integrable P 4 j y).const_mul _
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by positivity)
  have hZint : ∫ ω, Z ω ∂(gridMeasure P) =
      ∑ j ∈ Finset.range n, Real.sqrt (g.stepVarN γ j) ^ 4 * (3 * Fintype.card ι) := by
    rw [integral_finsetSum _ fun j _ =>
      (integrable_finsetSum _ fun y _ => chaos_pow_integrable P 4 j y).const_mul _]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, integral_finsetSum _ fun y _ => chaos_pow_integrable P 4 j y]
    congr 1
    rw [Finset.sum_congr rfl fun y _ => (chaos_coord_integral P (Finset.mem_range.1 hj) y
      (f := fun x => x ^ 4) (continuous_pow 4)).trans chaos_gauss_four]
    simp [Finset.card_univ, mul_comm]
  have hsub : {ω : GridSpace ι n Ωs | ∃ k : Fin n,
      r ≤ ‖gridX g γ ((k : ℕ) + 1) ω - gridX g γ k ω‖ +
        (g.time k.succ - g.time k.castSucc)} ⊆ {ω | (r / 2) ^ 4 ≤ Z ω} := by
    rintro ω ⟨k, hk⟩
    have hΔ : g.time k.succ - g.time k.castSucc ≤ g.mesh :=
      le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
        (Set.finite_range _).bddAbove k
    rw [gridX_succ_sub g γ k k.isLt ω] at hk
    have h1 : r / 2 ≤ ‖fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y‖ := by linarith
    change (r / 2) ^ 4 ≤ Z ω
    calc (r / 2) ^ 4 ≤ ‖fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y‖ ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
      _ ≤ ∑ y, |Real.sqrt (g.stepVarN γ k) * drawAt ω k y| ^ 4 := chaos_norm_pow_le _ (by norm_num)
      _ = Real.sqrt (g.stepVarN γ k) ^ 4 * ∑ y, drawAt ω k y ^ 4 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Even.pow_abs (by decide), mul_pow]
      _ ≤ Z ω := Finset.single_le_sum (f := fun j => Real.sqrt (g.stepVarN γ j) ^ 4 *
            ∑ y, drawAt ω j y ^ 4)
          (fun j _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by positivity))
          (Finset.mem_range.2 k.isLt)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hZ0) hZi ((r / 2) ^ 4)
  have hmono := measureReal_mono (μ := gridMeasure P) hsub (measure_ne_top _ _)
  have hsq : ∑ j ∈ Finset.range n, Real.sqrt (g.stepVarN γ j) ^ 4 * (3 * Fintype.card ι) ≤
      3 * Fintype.card ι * ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (chaos_sqrt_four_le _) (by positivity)
  have hSig : 0 ≤ (Fintype.card ι : ℝ) * ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  rw [hZint] at hmarkov
  set q := (gridMeasure P).real {ω | (r / 2) ^ 4 ≤ Z ω}
  have hr4 : (r / 2) ^ 4 = r ^ 4 / 16 := by ring
  have hq : r ^ 4 * q ≤ 48 * (Fintype.card ι * ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) := by
    have h1 := hmarkov.trans hsq
    rw [hr4] at h1
    linarith
  have hr0 : 0 ≤ r ^ 4 := by positivity
  have h2 := mul_le_mul_of_nonneg_right hmono hr0
  linarith

/-- The cubic sum of the steps: `∑_k ‖X_{k+1} − X_k‖_∞³ ≥ t` has probability at most
`2√(2/π)|ι|(∑_k v_k^{3/2})/t`. -/
theorem grid_cubeSum (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    (gridMeasure P).real {ω : GridSpace ι n Ωs | t ≤ ∑ j ∈ Finset.range n,
        ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3} ≤
      2 * Real.sqrt (2 / Real.pi) * Fintype.card ι *
        (∑ j ∈ Finset.range n, g.stepVarN γ j ^ (3 / 2 : ℝ)) / t := by
  have hP := chaos_isProb (ι := ι) P
  have hw3 : ∀ j ∈ Finset.range n, ∀ y : ι,
      Integrable (fun ω : GridSpace ι n Ωs => |drawAt ω j y| ^ 3) (gridMeasure P) :=
    fun j hj y => chaos_coord_integrable P (Finset.mem_range.1 hj) y (f := fun x => |x| ^ 3)
      (by fun_prop) (chaos_gauss_integrable_abs_pow 3)
  set Z : GridSpace ι n Ωs → ℝ := fun ω => ∑ j ∈ Finset.range n,
    Real.sqrt (g.stepVarN γ j) ^ 3 * ∑ y, |drawAt ω j y| ^ 3 with hZ
  have hZi : Integrable Z (gridMeasure P) := integrable_finsetSum _ fun j hj =>
    (integrable_finsetSum _ fun y _ => hw3 j hj y).const_mul _
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => by positivity)
  have hZint : ∫ ω, Z ω ∂(gridMeasure P) = ∑ j ∈ Finset.range n,
      Real.sqrt (g.stepVarN γ j) ^ 3 * (2 * Real.sqrt (2 / Real.pi) * Fintype.card ι) := by
    rw [integral_finsetSum _ fun j hj =>
      (integrable_finsetSum _ fun y _ => hw3 j hj y).const_mul _]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, integral_finsetSum _ fun y _ => hw3 j hj y]
    congr 1
    rw [Finset.sum_congr rfl fun y _ => (chaos_coord_integral P (Finset.mem_range.1 hj) y
      (f := fun x => |x| ^ 3) (by fun_prop)).trans chaos_gauss_abs_cube]
    simp [Finset.card_univ, mul_comm]
  have hsub : {ω : GridSpace ι n Ωs | t ≤ ∑ j ∈ Finset.range n,
      ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3} ⊆ {ω | t ≤ Z ω} := by
    intro ω hω
    have hω' : t ≤ ∑ j ∈ Finset.range n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 := hω
    change t ≤ Z ω
    refine le_trans hω' (Finset.sum_le_sum fun j hj => ?_)
    rw [gridX_succ_sub g γ j (Finset.mem_range.1 hj) ω]
    calc ‖fun y => Real.sqrt (g.stepVarN γ j) * drawAt ω j y‖ ^ 3
        ≤ ∑ y, |Real.sqrt (g.stepVarN γ j) * drawAt ω j y| ^ 3 :=
          chaos_norm_pow_le _ (by norm_num)
      _ = Real.sqrt (g.stepVarN γ j) ^ 3 * ∑ y, |drawAt ω j y| ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hZ0) hZi t
  have hmono := measureReal_mono (μ := gridMeasure P) hsub (measure_ne_top _ _)
  have hcube : ∑ j ∈ Finset.range n,
      Real.sqrt (g.stepVarN γ j) ^ 3 * (2 * Real.sqrt (2 / Real.pi) * Fintype.card ι) ≤
      2 * Real.sqrt (2 / Real.pi) * Fintype.card ι *
        ∑ j ∈ Finset.range n, g.stepVarN γ j ^ (3 / 2 : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (chaos_sqrt_cube_le _) (by positivity)
  rw [le_div_iff₀ ht, hZint] at *
  rw [mul_comm]
  calc t * (gridMeasure P).real _ ≤ t * (gridMeasure P).real {ω | t ≤ Z ω} :=
        mul_le_mul_of_nonneg_left hmono ht.le
    _ ≤ _ := hmarkov
    _ ≤ _ := hcube

end Chaos

end Anderson2D.Grid
