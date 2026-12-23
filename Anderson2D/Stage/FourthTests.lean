module

public import Anderson2D.Stage.FourthStep
public import Anderson2D.Stage.PassDiagTests
public import Anderson2D.Evol.Response

/-!
# The tests of the fourth moments

For §14.8 of Proposition 8 [wa:prop]. The observables are the weighted column moments
`∫(δ_lρ_xz)^{4l}D_xz² dc_z / B₄(s)` and the column moment `∫D_xz² dc_z`. This module bounds the
error terms `E_b, D_b` of (8.3) for these weights, by interpolation between the unweighted bounds
and the bound of `Z_h` of (14.11) [wa:high], and gives the stage tests of the observables: their
stop, causality, measurability and failure probability.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The full weight -/

/-- `h` increases with `ζ`. -/
theorem fourthTests_rowH_mono {δ ζ ζ' b r : ℝ} (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (h : ζ ≤ ζ')
    (hb : 0 ≤ b) (hr : 0 ≤ r) : rowH δ ζ b r ≤ rowH δ ζ' b r := by
  refine Real.exp_le_exp.2 (Real.rpow_le_rpow (mul_nonneg (mul_nonneg hδ hζ) hr) ?_ hb)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hδ) hr

/-- `h(ρ_xz) ≤ h(ρ_xy)h(ρ_yz)` for `0 ≤ b ≤ 1`. -/
theorem fourthTests_rowH_submul (d : RespData l) {δ ζ b : ℝ} (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (x y z : Site l) :
    rowH δ ζ b (d.rho x z) ≤ rowH δ ζ b (d.rho x y) * rowH δ ζ b (d.rho y z) := by
  have h0 : ∀ u v, 0 ≤ δ * ζ * d.rho u v := fun u v =>
    mul_nonneg (mul_nonneg hδ hζ) (fourth_rho_nonneg d u v)
  rw [rowH, rowH, rowH, ← Real.exp_add, Real.exp_le_exp]
  refine le_trans (Real.rpow_le_rpow (h0 x z) ?_ hb) (Real.rpow_add_le_add_rpow (h0 x y) (h0 y z)
    hb hb1)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (fourth_rho_triangle d x y z) (mul_nonneg hδ hζ)

/-- `(A_nt)^n ≤ W exp(α(Bt)^b)` for all `t ≥ 0` and `n ≤ n_max`, with one constant `W ≥ 1`. -/
theorem fourthTests_pow_exp (A : ℕ → ℝ) {B b α : ℝ} (hA : ∀ n, 0 ≤ A n) (hB : 0 < B)
    (hb : 0 < b) (hα : 0 < α) (nmax : ℕ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ n ≤ nmax, ∀ t : ℝ, 0 ≤ t →
      (A n * t) ^ n ≤ W * Real.exp (α * (B * t) ^ b) := by
  set k : ℕ → ℕ := fun n => ⌈(n : ℝ) / b⌉₊ with hk
  set Cn : ℕ → ℝ := fun n => (A n / B) ^ n * (1 + (k n).factorial / α ^ k n) with hCn
  have hC0 : ∀ n, 0 ≤ Cn n := fun n => by
    have h1 : 0 ≤ A n / B := div_nonneg (hA n) hB.le
    simp only [hCn]
    positivity
  have hS : 0 ≤ ∑ n ∈ Finset.range (nmax + 1), Cn n := Finset.sum_nonneg fun n _ => hC0 n
  refine ⟨1 + ∑ n ∈ Finset.range (nmax + 1), Cn n, by linarith, fun n hn t ht => ?_⟩
  have hBt : 0 ≤ B * t := mul_nonneg hB.le ht
  set u := (B * t) ^ b with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hBt _
  have hE : 1 ≤ Real.exp (α * u) := Real.one_le_exp (mul_nonneg hα.le hu0)
  have hpow : (B * t) ^ n ≤ (1 + (k n).factorial / α ^ k n) * Real.exp (α * u) := by
    have hfac : u ^ k n ≤ (k n).factorial / α ^ k n * Real.exp (α * u) := by
      have h1 := Real.pow_div_factorial_le_exp (α * u) (mul_nonneg hα.le hu0) (k n)
      rw [div_le_iff₀ (by positivity), mul_pow] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα _)]
      linarith
    have h2 : (B * t) ^ n ≤ 1 + u ^ k n := by
      rcases le_or_gt (B * t) 1 with h | h
      · have := pow_le_one₀ hBt h (n := n)
        have := pow_nonneg hu0 (k n)
        linarith
      · have hnk : (n : ℝ) ≤ b * k n := by
          have h3 := Nat.le_ceil ((n : ℝ) / b)
          rw [div_le_iff₀ hb] at h3
          simp only [hk]
          linarith
        have h4 : (B * t) ^ n ≤ u ^ k n := by
          rw [hu, ← Real.rpow_natCast (B * t) n, ← Real.rpow_natCast ((B * t) ^ b) (k n),
            ← Real.rpow_mul hBt]
          exact Real.rpow_le_rpow_of_exponent_le h.le hnk
        linarith
    refine h2.trans ?_
    rw [add_mul, one_mul]
    exact add_le_add hE hfac
  have e : (A n * t) ^ n = (A n / B) ^ n * (B * t) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hle : Cn n ≤ 1 + ∑ n ∈ Finset.range (nmax + 1), Cn n := by
    have := Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    linarith
  calc (A n * t) ^ n = (A n / B) ^ n * (B * t) ^ n := e
    _ ≤ (A n / B) ^ n * ((1 + (k n).factorial / α ^ k n) * Real.exp (α * u)) :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg (div_nonneg (hA n) hB.le) _)
    _ = Cn n * Real.exp (α * u) := by
        simp only [hCn]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-! ### Interpolation between two weights -/

/-- `∑ a^{1−α}b^α ≤ (∑a)^{1−α}(∑b)^α` for nonnegative `a, b` and `0 < α < 1`. -/
theorem fourthTests_holder_sum {ι : Type*} [Fintype ι] {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∑ i, a i ^ (1 - α) * b i ^ α ≤ (∑ i, a i) ^ (1 - α) * (∑ i, b i) ^ α := by
  have h1 : 0 < 1 - α := by linarith
  have hpq : (1 / (1 - α)).HolderConjugate (1 / α) := by
    refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
    · rw [lt_div_iff₀ h1]
      linarith
    · rw [one_div, one_div, inv_inv, inv_inv]
      ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (f := fun i => a i ^ (1 - α))
    (g := fun i => b i ^ α) (fun i _ => Real.rpow_nonneg (ha i) _)
    (fun i _ => Real.rpow_nonneg (hb i) _)
  have e1 : ∀ i, (a i ^ (1 - α)) ^ (1 / (1 - α)) = a i := fun i => by
    rw [← Real.rpow_mul (ha i), mul_one_div_cancel h1.ne', Real.rpow_one]
  have e2 : ∀ i, (b i ^ α) ^ (1 / α) = b i := fun i => by
    rw [← Real.rpow_mul (hb i), mul_one_div_cancel hα.ne', Real.rpow_one]
  simp only [e1, e2, one_div_one_div] at h
  exact h

/-- `‖x‖⁴_{4,c} = ∑|x_a|⁴/c_a`. -/
theorem fourthTests_w4 {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (x : Site l → ℂ) :
    wNorm 4 c x ^ 4 = ∑ a, ‖x a‖ ^ 4 / c a := by
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖x a‖ ^ (4 : ℝ) = ‖x a‖ ^ 4 / c a := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_inv_mul]
  have h0 : 0 ≤ ∑ a, ‖x a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a)
  unfold wNorm
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by
    norm_num, Real.rpow_one]

/-- The weighted norm is nonnegative for nonnegative weights. -/
private theorem fourthTests_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- A weight `w ≤ WH^α` is interpolated between `1` and `H` in `L⁴(c)`:
`‖wf‖_{4,c} ≤ W‖f‖_{4,c}^{1−α}‖Hf‖_{4,c}^α`. -/
theorem fourthTests_interp {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {w H : Site l → ℝ}
    (f : Site l → ℂ) {W α : ℝ} (hW : 0 ≤ W) (hα : 0 < α) (hα1 : α < 1) (hH : ∀ y, 0 ≤ H y)
    (hw0 : ∀ y, 0 ≤ w y) (hw : ∀ y, w y ≤ W * H y ^ α) :
    wNorm 4 c (fun y => (w y : ℂ) * f y) ≤
      W * wNorm 4 c f ^ (1 - α) * wNorm 4 c (fun y => (H y : ℂ) * f y) ^ α := by
  have hc0 : ∀ a, 0 ≤ c a := fun a => (hc a).le
  have hN := fourthTests_wNorm_nonneg 4 hc0 f
  have hM := fourthTests_wNorm_nonneg 4 hc0 (fun y => (H y : ℂ) * f y)
  have hR : 0 ≤ W * wNorm 4 c f ^ (1 - α) * wNorm 4 c (fun y => (H y : ℂ) * f y) ^ α :=
    mul_nonneg (mul_nonneg hW (Real.rpow_nonneg hN _)) (Real.rpow_nonneg hM _)
  refine (pow_le_pow_iff_left₀ (fourthTests_wNorm_nonneg 4 hc0 _) hR
    (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  have e4 : ∀ (x α' : ℝ), 0 ≤ x → (x ^ α') ^ 4 = (x ^ 4) ^ α' := fun x α' hx => by
    rw [← Real.rpow_natCast (x ^ α'), ← Real.rpow_mul hx, ← Real.rpow_natCast x 4,
      ← Real.rpow_mul hx, mul_comm]
  rw [mul_pow, mul_pow, e4 _ _ hN, e4 _ _ hM, fourthTests_w4 hc0, fourthTests_w4 hc0,
    fourthTests_w4 hc0, mul_assoc]
  set F : Site l → ℝ := fun y => ‖f y‖ ^ 4 / c y with hF
  set G : Site l → ℝ := fun y => ‖(H y : ℂ) * f y‖ ^ 4 / c y with hG
  have hF0 : ∀ y, 0 ≤ F y := fun y => div_nonneg (by positivity) (hc0 y)
  have hG0 : ∀ y, 0 ≤ G y := fun y => div_nonneg (by positivity) (hc0 y)
  have hGF : ∀ y, G y = H y ^ 4 * F y := fun y => by
    simp only [hF, hG, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH y)]
    ring
  have hpt : ∀ y, ‖(w y : ℂ) * f y‖ ^ 4 / c y ≤ W ^ 4 * (F y ^ (1 - α) * G y ^ α) := by
    intro y
    have h1 : w y ^ 4 ≤ W ^ 4 * (H y ^ 4) ^ α := by
      refine (pow_le_pow_left₀ (hw0 y) (hw y) 4).trans (le_of_eq ?_)
      rw [mul_pow, e4 _ _ (hH y)]
    have h2 : F y ^ (1 - α) * G y ^ α = (H y ^ 4) ^ α * F y := by
      rw [hGF, Real.mul_rpow (pow_nonneg (hH y) 4) (hF0 y), mul_left_comm,
        ← Real.rpow_add_of_nonneg (hF0 y) (by linarith) hα.le, sub_add_cancel, Real.rpow_one]
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 y), mul_pow, mul_div_assoc,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (hF0 y)
  refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (fourthTests_holder_sum hF0 hG0 hα hα1) (pow_nonneg hW 4)

/-- `fourthTests_interp` for a family, in the square sum:
`∑‖wf_j‖² ≤ W²(∑‖f_j‖²)^{1−α}(∑‖Hf_j‖²)^α`. -/
theorem fourthTests_interp_sum {ι : Type*} [Fintype ι] {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {w H : Site l → ℝ} (f : ι → Site l → ℂ) {W α : ℝ} (hW : 0 ≤ W) (hα : 0 < α) (hα1 : α < 1)
    (hH : ∀ y, 0 ≤ H y) (hw0 : ∀ y, 0 ≤ w y) (hw : ∀ y, w y ≤ W * H y ^ α) :
    ∑ j, wNorm 4 c (fun y => (w y : ℂ) * f j y) ^ 2 ≤
      W ^ 2 * ((∑ j, wNorm 4 c (f j) ^ 2) ^ (1 - α) *
        (∑ j, wNorm 4 c (fun y => (H y : ℂ) * f j y) ^ 2) ^ α) := by
  have hc0 : ∀ a, 0 ≤ c a := fun a => (hc a).le
  have hN : ∀ j, 0 ≤ wNorm 4 c (f j) := fun j => fourthTests_wNorm_nonneg 4 hc0 _
  have hM : ∀ j, 0 ≤ wNorm 4 c (fun y => (H y : ℂ) * f j y) := fun j =>
    fourthTests_wNorm_nonneg 4 hc0 _
  have e2 : ∀ (x α' : ℝ), 0 ≤ x → (x ^ α') ^ 2 = (x ^ 2) ^ α' := fun x α' hx => by
    rw [← Real.rpow_natCast (x ^ α'), ← Real.rpow_mul hx, ← Real.rpow_natCast x 2,
      ← Real.rpow_mul hx, mul_comm]
  have hpt : ∀ j, wNorm 4 c (fun y => (w y : ℂ) * f j y) ^ 2 ≤
      W ^ 2 * ((wNorm 4 c (f j) ^ 2) ^ (1 - α) *
        (wNorm 4 c (fun y => (H y : ℂ) * f j y) ^ 2) ^ α) := by
    intro j
    have h := fourthTests_interp hc (f j) hW hα hα1 hH hw0 hw
    refine (pow_le_pow_left₀ (fourthTests_wNorm_nonneg 4 hc0 _) h 2).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, e2 _ _ (hN j), e2 _ _ (hM j), mul_assoc]
  refine (Finset.sum_le_sum fun j _ => hpt j).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (fourthTests_holder_sum (fun j => sq_nonneg _)
    (fun j => sq_nonneg _) hα hα1) (sq_nonneg _)

/-! ### The unweighted error terms -/

/-- At a root state `C` and `D` are symmetric, the masses are positive and the rows of `P` sum
to one. -/
private theorem fourthTests_root (d : RespData l) (hd : RootState d) :
    (∀ a b, d.C b a = d.C a b) ∧ (∀ a, 0 < d.mass a) ∧ (∀ a b, d.D b a = d.D a b) ∧
      ∀ a, ∑ b, d.mass b * d.D a b = 1 := by
  obtain ⟨-, hrow, -, -, hmass, -⟩ := field_markov d hd
  obtain ⟨-, -, H, E, hH, hroot, hG⟩ := hd
  have hGs : ∀ a b, d.G b a = d.G a b := fun a b => by
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hroot.1 a b
  have hC : ∀ a b, d.C b a = d.C a b := fun a b => by
    simp only [RespData.C, of_apply, hGs a b]
    ring
  refine ⟨hC, hmass, fun a b => ?_, hrow⟩
  simp only [RespData.D, hC a b]
  ring

/-- `‖gz‖_{4/3,c} ≤ ‖g‖_{2,c}(∑|z|⁴/c)^{1/4}` (Hölder with exponents `3/2` and `3`). -/
private theorem fourthTests_holder43 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (g z : Site l → ℂ) :
    wNorm (4 / 3) c (fun a => g a * z a) ≤
      (∑ a, c a * ‖g a‖ ^ 2) ^ (1 / 2 : ℝ) * (∑ a, ‖z a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  set F : Site l → ℝ := fun a => c a ^ (2 / 3 : ℝ) * ‖g a‖ ^ (4 / 3 : ℝ) with hFdef
  set G : Site l → ℝ := fun a => c a ^ (-(1 / 3) : ℝ) * ‖z a‖ ^ (4 / 3 : ℝ) with hGdef
  have hFG : ∀ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖g a * z a‖ ^ (4 / 3 : ℝ) = F a * G a := by
    intro a
    have e : c a ^ (1 - (4 / 3 : ℝ) / 2) = c a ^ (2 / 3 : ℝ) * c a ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add (hc a)]
      norm_num
    simp only [hFdef, hGdef]
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), e]
    ring
  have hF : ∀ a, F a ^ (3 / 2 : ℝ) = c a * ‖g a‖ ^ 2 := fun a => by
    simp only [hFdef]
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (hc a).le, ← Real.rpow_mul (norm_nonneg _),
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
      show (4 / 3 : ℝ) * (3 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_one, Real.rpow_natCast]
  have hG : ∀ a, G a ^ (3 : ℝ) = ‖z a‖ ^ 4 / c a := fun a => by
    simp only [hGdef]
    rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (hc a).le, ← Real.rpow_mul (norm_nonneg _),
      show (-(1 / 3) : ℝ) * 3 = -1 by norm_num,
      show (4 / 3 : ℝ) * 3 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg_one, Real.rpow_natCast,
      inv_mul_eq_div]
  have hF0 : ∀ a, 0 ≤ F a := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hG0 : ∀ a, 0 ≤ G a := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq (f := F) (g := G)
    (fun a _ => hF0 a) (fun a _ => hG0 a)
  simp only [hF, hG] at h
  have hS1 : 0 ≤ ∑ a, c a * ‖g a‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)
  have hS2 : 0 ≤ ∑ a, ‖z a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a).le
  unfold wNorm
  simp only [hFG]
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg (hF0 a) (hG0 a)) h
    (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hS1 _) (Real.rpow_nonneg hS2 _), ← Real.rpow_mul hS1,
    ← Real.rpow_mul hS2]
  norm_num

/-- `‖x‖_{2,c}` is the Euclidean norm of `x`. -/
private theorem fourthTests_w2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  have e : ∀ a, c a ^ (1 - (2 : ℝ) / 2) * ‖x a‖ ^ (2 : ℝ) = ‖x a‖ ^ 2 := fun a => by
    rw [show (1 - (2 : ℝ) / 2) = 0 by norm_num, Real.rpow_zero, one_mul,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold wNorm
  simp only [e]
  rw [Real.sqrt_eq_rpow]

/-- The triangle inequality of the Euclidean norm on the sites. -/
private theorem fourthTests_l2_add (f g : Site l → ℂ) :
    Real.sqrt (∑ a, ‖f a + g a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖f a‖ ^ 2) + Real.sqrt (∑ a, ‖g a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 g)
  simpa only [EuclideanSpace.norm_eq, WithLp.ofLp_add, Pi.add_apply] using h

/-- The unweighted noise term of (8.3) [eq-A11-11-428] at a root state, by the mixed norm of
(13.8) [cl:mixed]: `‖C(gz)‖_{4,c} ≤ C_mC₀(J₀/𝔪)^{1/6}J₀^{1/4}` for a direction `g` with
`∫|g|²dc ≤ C₀²/𝔪`. -/
private theorem fourthTests_D0 {Cm C₀ : ℝ} (hCm : 0 < Cm) (hC₀ : 0 < C₀) (d : RespData l)
    (hd : RootState d)
    (hMix : MixLe d.mass d.C (Cm * Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ)))
    (g : Site l → ℂ) (hg : ∑ z, d.mass z * ‖g z‖ ^ 2 ≤ C₀ ^ 2 / d.m) (x : Site l) :
    wNorm 4 d.mass (d.C *ᵥ fun z => g z * colZ d x z) ≤
      Cm * C₀ * (d.J 0 / d.m) ^ (1 / 6 : ℝ) * d.J 0 ^ (1 / 4 : ℝ) := by
  obtain ⟨hCs, hc, -, -⟩ := fourthTests_root d hd
  have hm : 0 < d.m := hd.2.1
  have hzsq : ∀ y, ‖colZ d x y‖ ^ 2 = d.mass y * d.D x y := by
    intro y
    have hcx := hc x
    have hcy := hc y
    simp only [colZ, RespData.D, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (mul_nonneg hm.le hcx.le), hCs x y]
    field_simp
  have hJrow : ∑ y, d.mass y * d.D x y ^ 2 ≤ d.J 0 := by
    have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    simpa only [RespData.J, mul_zero, pow_zero, mul_one] using h
  have h4 : ∑ z, ‖colZ d x z‖ ^ 4 / d.mass z = ∑ y, d.mass y * d.D x y ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcy := hc y
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hzsq y]
    field_simp
  have hS0 : 0 ≤ ∑ y, d.mass y * d.D x y ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hc y).le (sq_nonneg _)
  have hJ0 : 0 ≤ d.J 0 := hS0.trans hJrow
  have hε0 : 0 ≤ d.J 0 / d.m := div_nonneg hJ0 hm.le
  have hsm : 0 < Real.sqrt d.m := Real.sqrt_pos.2 hm
  have h2 := fourthTests_holder43 hc g (colZ d x)
  have h3 : (∑ z, d.mass z * ‖g z‖ ^ 2) ^ (1 / 2 : ℝ) ≤ C₀ / Real.sqrt d.m := by
    calc (∑ z, d.mass z * ‖g z‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (C₀ ^ 2 / d.m) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun z _ =>
            mul_nonneg (hc z).le (sq_nonneg _)) hg (by norm_num)
      _ = C₀ / Real.sqrt d.m := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hC₀.le]
  have h5 : (∑ z, ‖colZ d x z‖ ^ 4 / d.mass z) ^ (1 / 4 : ℝ) ≤ d.J 0 ^ (1 / 4 : ℝ) := by
    rw [h4]
    exact Real.rpow_le_rpow hS0 hJrow (by norm_num)
  have h6 : wNorm (4 / 3) d.mass (fun z => g z * colZ d x z) ≤
      C₀ / Real.sqrt d.m * d.J 0 ^ (1 / 4 : ℝ) :=
    h2.trans (mul_le_mul h3 h5 (Real.rpow_nonneg (by rw [h4]; exact hS0) _)
      (div_nonneg hC₀.le hsm.le))
  have hA : 0 ≤ Cm * Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ) := by
    have := Real.rpow_nonneg hε0 (1 / 6 : ℝ)
    positivity
  refine (hMix _).trans ((mul_le_mul_of_nonneg_left h6 hA).trans (le_of_eq ?_))
  field_simp

/-- The unweighted drift terms of (8.3) [eq-A11-11-428] at a root state: with
`ε = J₀/𝔪` and `U = (2𝔪ε^{1/3})^{1/4}√ε(2C_w(1 + log M) + √C_w)`, both `‖C(𝒱z)‖_{4,c} ≤ U` and
`∑_j‖C(u_jz)‖²_{4,c} ≤ U²`, from (13.8) [cl:mixed] and the bounds (8.1)–(8.2). -/
private theorem fourthTests_E0 {Cw M : ℝ} (hCw : 0 < Cw) (hM : 1 < M) (d : RespData l)
    (hd : RootState d)
    (h4 : ∀ w : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ w) ^ 4 ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * wNorm 2 d.mass w ^ 4)
    (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ Cw * (d.J 0 / d.m))
    (hv : ∀ x, ‖d.v x‖ ≤ Cw * (1 + Real.log M) * Real.sqrt (d.J 0 / d.m))
    (hB : ∀ (w : Site l → ℝ) (A p : ℝ), (∀ x, 0 < w x) → 1 ≤ A → 1 ≤ p →
      (∀ x, ∑ y, ‖(w y / w x : ℝ) * d.C y x‖ ^ 2 ≤ A ^ 2 * (d.m * d.mass x)) →
      (∀ x, ∑ y, ‖(w x / w y : ℝ) * d.C y x‖ ^ 2 ≤ A ^ 2 * (d.m * d.mass x)) →
      ∀ f : Site l → ℂ, wNorm p d.mass (fun x => (w x : ℂ) * (d.B *ᵥ fun y => f y / w y) x) ≤
        Cw * A * Real.sqrt (d.J 0 / d.m) * wNorm p d.mass f)
    (x : Site l) :
    wNorm 4 d.mass (d.C *ᵥ (d.Vc *ᵥ colZ d x)) ≤
        (2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (d.J 0 / d.m) *
          (2 * Cw * (1 + Real.log M) + Real.sqrt Cw) ∧
      ∑ j, wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * colZ d x y) ^ 2 ≤
        ((2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (d.J 0 / d.m) *
          (2 * Cw * (1 + Real.log M) + Real.sqrt Cw)) ^ 2 := by
  obtain ⟨hCs, hc, -, hmk⟩ := fourthTests_root d hd
  have hm : 0 < d.m := hd.2.1
  have hc0 : ∀ a, 0 ≤ d.mass a := fun a => (hc a).le
  set ε := d.J 0 / d.m with hε
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (by simp)) (sq_nonneg _)
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM.le
  set z := colZ d x with hz_def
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
    exact Finset.sum_congr rfl fun b _ => by rw [hCs y b]
  have hz : ∑ y, ‖z y‖ ^ 2 = 1 := by
    have hpos : 0 < d.m * d.mass x := mul_pos hm (hc x)
    have e : ∀ y, ‖z y‖ ^ 2 = ‖d.C y x‖ ^ 2 / (d.m * d.mass x) := fun y => by
      simp only [hz_def, colZ, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hpos.le]
    simp only [e, ← Finset.sum_div, hcol x]
    exact div_self hpos.ne'
  set κ : ℝ := (2 * d.m * ε ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) with hκ
  have h2m : 0 ≤ 2 * d.m * ε ^ (1 / 3 : ℝ) := by
    have := Real.rpow_nonneg hε0 (1 / 3 : ℝ)
    positivity
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg h2m _
  have hκ4 : κ ^ 4 = 2 * d.m * ε ^ (1 / 3 : ℝ) := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul h2m]
    norm_num
  have hC4 : ∀ w : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ w) ≤
      κ * Real.sqrt (∑ y, ‖w y‖ ^ 2) := by
    intro w
    have h1 := h4 w
    rw [fourthTests_w2] at h1
    refine (pow_le_pow_iff_left₀ (fourthTests_wNorm_nonneg 4 hc0 _)
      (mul_nonneg hκ0 (Real.sqrt_nonneg _)) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, hκ4]
    exact h1
  have hsC := Real.sqrt_nonneg Cw
  have hsε := Real.sqrt_nonneg ε
  have hF : 0 ≤ 2 * Cw * (1 + Real.log M) + Real.sqrt Cw := by
    have : 0 ≤ Cw * (1 + Real.log M) := mul_nonneg hCw.le (by linarith)
    linarith
  -- the field part
  have hVz : Real.sqrt (∑ y, ‖(d.Vc *ᵥ z) y‖ ^ 2) ≤
      2 * Cw * (1 + Real.log M) * Real.sqrt ε := by
    have e : ∀ y, (d.Vc *ᵥ z) y = d.v y * z y + (d.B *ᵥ z) y := by
      intro y
      simp [RespData.Vc, add_mulVec, mulVec_diagonal]
    simp only [e]
    refine (fourthTests_l2_add _ _).trans ?_
    have h1 : Real.sqrt (∑ y, ‖d.v y * z y‖ ^ 2) ≤ Cw * (1 + Real.log M) * Real.sqrt ε := by
      have h2 : ∑ y, ‖d.v y * z y‖ ^ 2 ≤
          (Cw * (1 + Real.log M) * Real.sqrt ε) ^ 2 * ∑ y, ‖z y‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv y) 2) (sq_nonneg _)
      rw [hz, mul_one] at h2
      refine (Real.sqrt_le_sqrt h2).trans (le_of_eq (Real.sqrt_sq ?_))
      exact mul_nonneg (mul_nonneg hCw.le (by linarith)) hsε
    have h3 : Real.sqrt (∑ y, ‖(d.B *ᵥ z) y‖ ^ 2) ≤ Cw * Real.sqrt ε := by
      have h5 := hB (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl (by norm_num)
        (fun y => by simp [hcol y]) (fun y => by simp [hcol y]) z
      simp only [Complex.ofReal_one, one_mul, div_one] at h5
      rw [fourthTests_w2, fourthTests_w2, hz, Real.sqrt_one] at h5
      linarith
    have h6 : Cw * Real.sqrt ε ≤ Cw * (1 + Real.log M) * Real.sqrt ε := by
      have := mul_nonneg (mul_nonneg hCw.le hsε) hlogM
      nlinarith
    linarith
  constructor
  · refine (hC4 _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hVz hκ0
    refine h1.trans ?_
    have : 0 ≤ κ * Real.sqrt ε * Real.sqrt Cw := mul_nonneg (mul_nonneg hκ0 hsε) hsC
    nlinarith
  · have hUz : ∑ j, ∑ y, ‖d.u j y * z y‖ ^ 2 ≤ Cw * ε := by
      rw [Finset.sum_comm]
      calc ∑ y, ∑ j, ‖d.u j y * z y‖ ^ 2 = ∑ y, ‖z y‖ ^ 2 * ∑ j, ‖d.u j y‖ ^ 2 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow, mul_comm]
        _ ≤ ∑ y, ‖z y‖ ^ 2 * (Cw * ε) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (sq_nonneg _)
        _ = Cw * ε := by rw [← Finset.sum_mul, hz, one_mul]
    have h1 : ∑ j, wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2 ≤ κ ^ 2 * (Cw * ε) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hUz (sq_nonneg κ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 := hC4 (fun y => d.u j y * z y)
      calc wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2 ≤
            (κ * Real.sqrt (∑ y, ‖d.u j y * z y‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (fourthTests_wNorm_nonneg 4 hc0 _) h2 2
        _ = κ ^ 2 * ∑ y, ‖d.u j y * z y‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _)]
    refine h1.trans ?_
    have h7 : Cw * ε = (Real.sqrt ε * Real.sqrt Cw) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε0, Real.sq_sqrt hCw.le, mul_comm]
    rw [h7, ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hκ0 (mul_nonneg hsε hsC)) ?_ 2
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hκ0 hsε)
    have : 0 ≤ Cw * (1 + Real.log M) := mul_nonneg hCw.le (by linarith)
    linarith

/-! ### The bounds with the full weight -/

/-- For `|M_uv| ≤ R|C_uv|`, a symmetric submultiplicative weight `K` with `K_uv|C_uv| ≤ Q` and a
vector with `K_xv|w_v| ≤ W`: `K_xu|(Mw)_u| ≤ |sites| R Q W`. -/
private theorem fourthTests_conj {K : Site l → Site l → ℝ} (hK0 : ∀ x y, 0 ≤ K x y)
    (hKs : ∀ x y, K x y = K y x) (hKm : ∀ x y z, K x z ≤ K x y * K y z)
    {C M : Matrix (Site l) (Site l) ℂ} {R Q W : ℝ} (hR : 0 ≤ R)
    (hM : ∀ u v, ‖M u v‖ ≤ R * ‖C u v‖) (hQ : ∀ u v, K u v * ‖C u v‖ ≤ Q) (x : Site l)
    (w : Site l → ℂ) (hw : ∀ v, K x v * ‖w v‖ ≤ W) (u : Site l) :
    K x u * ‖(M *ᵥ w) u‖ ≤ Fintype.card (Site l) * R * Q * W := by
  have hQ0 : 0 ≤ Q := (mul_nonneg (hK0 u u) (norm_nonneg _)).trans (hQ u u)
  have hpt : ∀ v, K x u * ‖M u v * w v‖ ≤ R * Q * W := by
    intro v
    rw [norm_mul]
    have h1 : K x u ≤ K x v * K u v := by
      rw [hKs u v]
      exact hKm x v u
    have h2 : 0 ≤ K x v * ‖w v‖ := mul_nonneg (hK0 x v) (norm_nonneg _)
    calc K x u * (‖M u v‖ * ‖w v‖) ≤ (K x v * K u v) * ((R * ‖C u v‖) * ‖w v‖) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right (hM u v) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (hK0 _ _) (hK0 _ _))
      _ = R * (K u v * ‖C u v‖) * (K x v * ‖w v‖) := by ring
      _ ≤ R * Q * W := mul_le_mul (mul_le_mul_of_nonneg_left (hQ u v) hR) (hw v) h2
          (mul_nonneg hR hQ0)
  calc K x u * ‖(M *ᵥ w) u‖ ≤ K x u * ∑ v, ‖M u v * w v‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hK0 x u)
    _ = ∑ v, K x u * ‖M u v * w v‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _v : Site l, R * Q * W := Finset.sum_le_sum fun v _ => hpt v
    _ = Fintype.card (Site l) * R * Q * W := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- A function bounded by `B` has `‖f‖_{4,c} ≤ P^{1/2}B` when there are at most `P` sites and
`c ≥ P^{−1}`. -/
private theorem fourthTests_sup_w4 {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {P B : ℝ} (hP : 0 < P)
    (hcard : (Fintype.card (Site l) : ℝ) ≤ P) (hcP : ∀ y, P⁻¹ ≤ c y) (hB : 0 ≤ B)
    (f : Site l → ℂ) (hf : ∀ y, ‖f y‖ ≤ B) : wNorm 4 c f ≤ P ^ (1 / 2 : ℝ) * B := by
  have hc0 : ∀ a, 0 ≤ c a := fun a => (hc a).le
  refine (pow_le_pow_iff_left₀ (fourthTests_wNorm_nonneg 4 hc0 _)
    (mul_nonneg (Real.rpow_nonneg hP.le _) hB) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  have e : (P ^ (1 / 2 : ℝ)) ^ 4 = P ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
    norm_num
  rw [fourthTests_w4 hc0, mul_pow, e]
  have hpt : ∀ y, ‖f y‖ ^ 4 / c y ≤ B ^ 4 * P := by
    intro y
    rw [div_eq_mul_inv]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hf y) 4) ?_ (inv_nonneg.2 (hc0 y))
      (pow_nonneg hB 4)
    exact inv_le_of_inv_le₀ hP (hcP y)
  refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg hB 4) hP.le)
  nlinarith

/-! ### The error terms of the weighted column moment -/

/-- The exponent of `M` in the bounds with the full weight: `N = 6a + 4q + 4`, for a size `M^a`
and `K_xy|C_xy| ≤ M^q`. -/
def fourthTests_N (a q : ℝ) : ℝ := 6 * a + 4 * q + 4

/-- The error terms `E_b, D_b` of (8.3) [eq-A11-11-428] at a root state for a weight
`b_y ≤ W K_xy^α`, where `K ≥ 0` is symmetric, submultiplicative and `K_xy|C_xy| ≤ M^q`:
`D_b ≤ W U_D^{1−α}(M^N)^α` and `E_b ≤ 2W U_E^{1−α}(M^N)^α`, with the unweighted bounds
`U_D = C_mC₀(J/𝔪)^{1/6}J^{1/4}` and
`U_E = (2𝔪(J/𝔪)^{1/3})^{1/4}√(J/𝔪)(2C_w(1 + log M) + √C_w)`. -/
theorem fourthTests_err_det (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ Cm Cw Ke : ℝ, 0 < Cm ∧ 0 < Cw ∧ 2 ≤ Ke ∧
      ∀ (l : ℕ) [NeZero l] (d : RespData l) (M J q : ℝ) (K : Site l → Site l → ℝ),
        RootState d → InvBound d C₀ → PolySize d M a → Ke ≤ M → d.J 0 ≤ J → J ≤ d.m → 0 ≤ q →
        (∀ x y, 0 ≤ K x y) → (∀ x y, K x y = K y x) → (∀ x y z, K x z ≤ K x y * K y z) →
        (∀ x y, K x y * ‖d.C x y‖ ≤ M ^ q) →
        ∀ (x : Site l) (b : Site l → ℝ) (W α T : ℝ), 0 ≤ W → 0 < α → α < 1 → 1 ≤ T →
          (∀ y, 0 ≤ b y) → (∀ y, b y ≤ W * K x y ^ α) →
          colD d 2 b x T ≤
              W * (Cm * C₀ * (J / d.m) ^ (1 / 6 : ℝ) * J ^ (1 / 4 : ℝ)) ^ (1 - α) *
                (M ^ fourthTests_N a q) ^ α ∧
            colE d 2 b x T ≤
              2 * W * ((2 * d.m * (J / d.m) ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (J / d.m) *
                (2 * Cw * (1 + Real.log M) + Real.sqrt Cw)) ^ (1 - α) *
                  (M ^ fourthTests_N a q) ^ α := by
  obtain ⟨Cm, hCm, hmix⟩ := cl_mixed
  obtain ⟨Cw, hCw, hwi⟩ := warm_inverse C₀ a hC₀ ha
  have hC00 : 0 < C₀ := by linarith
  refine ⟨Cm, Cw, 9 * Cw ^ 2 + 3 * Cw + C₀ + 2, hCm, hCw, by nlinarith, ?_⟩
  intro l _ d M J q K hd hinv hsize hKe hJ hJm hq hK0 hKs hKm hKC x b W α T hW hα hα1 hT hb0 hb
  have hM2 : 2 ≤ M := by nlinarith
  have hM1 : 1 < M := by linarith
  have hM0 : 0 < M := by linarith
  have hM1' : 1 ≤ M := hM1.le
  have hMC₀ : C₀ ≤ M := by nlinarith
  obtain ⟨hβ, hm, H, E, hH, hroot, hG⟩ := id hd
  obtain ⟨hu, hξ, -, -, -, hv, hB⟩ := hwi l H E M d hH.1 hH.2 hβ hm hM1 hroot hG hinv hsize
  obtain ⟨hmix4, hMix⟩ := hmix l H E d hH.1 hH.2 hβ hm hroot hG
  obtain ⟨hCs, hc, -, -⟩ := fourthTests_root d hd
  have hc0 : ∀ y, 0 ≤ d.mass y := fun y => (hc y).le
  obtain ⟨hcard, hcP, hmlo, -⟩ := hsize
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (by simp)) (sq_nonneg _)
  have hJ00 : 0 ≤ J := hJ0.trans hJ
  set ε := d.J 0 / d.m with hε
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hε1 : ε ≤ 1 := (div_le_one hm).2 (hJ.trans hJm)
  have hεJ : ε ≤ J / d.m := div_le_div_of_nonneg_right hJ hm.le
  have hsε : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 hε1
  set P := M ^ a with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hM0 _
  have hPinv : M ^ (-a) = P⁻¹ := Real.rpow_neg hM0.le _
  have hcP' : ∀ y, P⁻¹ ≤ d.mass y := fun y => hPinv ▸ (hcP y).1
  have hmP : P⁻¹ ≤ d.m := hPinv ▸ hmlo
  -- powers of `M`
  have hpow : ∀ s t : ℝ, M ^ s * M ^ t = M ^ (s + t) := fun s t => (Real.rpow_add hM0 s t).symm
  have hmono : ∀ {s t : ℝ}, s ≤ t → M ^ s ≤ M ^ t := fun h =>
    Real.rpow_le_rpow_of_exponent_le hM1' h
  have hpos : ∀ s : ℝ, 0 < M ^ s := fun s => Real.rpow_pos_of_pos hM0 s
  have hMs : M ^ (1 : ℝ) = M := Real.rpow_one M
  have h1s : ∀ s : ℝ, 0 ≤ s → 1 ≤ M ^ s := fun s hs => Real.one_le_rpow hM1' hs
  -- the column of the state
  have hsqm : ∀ y, 1 / Real.sqrt (d.m * d.mass y) ≤ P := by
    intro y
    have h1 : (P⁻¹) ^ 2 ≤ d.m * d.mass y := by
      rw [sq]
      exact mul_le_mul hmP (hcP' y) (inv_nonneg.2 hP0.le) hm.le
    have h2 : P⁻¹ ≤ Real.sqrt (d.m * d.mass y) := by
      rw [← Real.sqrt_sq (inv_nonneg.2 hP0.le)]
      exact Real.sqrt_le_sqrt h1
    rw [one_div]
    exact inv_le_of_inv_le₀ hP0 h2
  set z := colZ d x with hz_def
  have hKz : ∀ u, K x u * ‖z u‖ ≤ M ^ (q + a) := by
    intro u
    have h1 : K x u * ‖z u‖ = (K u x * ‖d.C u x‖) * (1 / Real.sqrt (d.m * d.mass x)) := by
      rw [hKs x u]
      simp only [hz_def, colZ, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
    rw [h1, ← hpow]
    exact mul_le_mul (hKC u x) (hsqm x) (by positivity) (hpos q).le
  have hKC' : ∀ u v, K u v * ‖d.C u v‖ ≤ M ^ q := hKC
  have hC1 : ∀ u v, ‖d.C u v‖ ≤ 1 * ‖d.C u v‖ := fun u v => by rw [one_mul]
  -- the weighted norm of a function bounded in the weight
  have hnorm : ∀ (f : Site l → ℂ) (s : ℝ), (∀ y, K x y * ‖f y‖ ≤ M ^ s) →
      wNorm 4 d.mass (fun y => (K x y : ℂ) * f y) ≤ M ^ (a / 2 + s) := by
    intro f s hf
    have h := fourthTests_sup_w4 hc hP0 hcard hcP' (hpos s).le (fun y => (K x y : ℂ) * f y)
      (fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK0 x y)]
        exact hf y)
    have e : P ^ (1 / 2 : ℝ) * M ^ s = M ^ (a / 2 + s) := by
      rw [hP, ← Real.rpow_mul hM0.le, hpow]
      congr 1
      ring
    exact h.trans e.le
  -- `C` applied to a vector bounded in the weight
  have hCw' : ∀ (w : Site l → ℂ) (s : ℝ), (∀ v, K x v * ‖w v‖ ≤ M ^ s) →
      ∀ y, K x y * ‖(d.C *ᵥ w) y‖ ≤ M ^ (a + q + s) := by
    intro w s hw y
    refine (fourthTests_conj hK0 hKs hKm zero_le_one hC1 hKC' x w hw y).trans ?_
    rw [mul_one, ← hpow, ← hpow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (hpos q).le) (hpos s).le
  -- the noise direction
  have hgsup : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 → ∀ u,
      ‖∑ j, (θ j : ℂ) * d.ξ j u‖ ≤ C₀ * P := by
    intro θ hθ u
    have h1 := (Finset.single_le_sum (f := fun y => d.mass y * ‖∑ j, (θ j : ℂ) * d.ξ j y‖ ^ 2)
      (fun y _ => mul_nonneg (hc0 y) (sq_nonneg _)) (Finset.mem_univ u)).trans (hξ θ hθ)
    have h2 : ‖∑ j, (θ j : ℂ) * d.ξ j u‖ ^ 2 ≤ (C₀ * P) ^ 2 := by
      have h3 : ‖∑ j, (θ j : ℂ) * d.ξ j u‖ ^ 2 ≤ C₀ ^ 2 / d.m / d.mass u := by
        rw [le_div_iff₀ (hc u), mul_comm]
        exact h1
      refine h3.trans ?_
      have h4 := hsqm u
      have h5 : (1 / Real.sqrt (d.m * d.mass u)) ^ 2 ≤ P ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4 2
      rw [div_pow, one_pow, Real.sq_sqrt (mul_nonneg hm.le (hc0 u))] at h5
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg C₀)
      rw [mul_one_div] at h6
      rw [div_div, mul_pow]
      exact h6
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC00.le hP0.le) two_ne_zero).1 h2
  -- the noise part with the full weight
  have hDfull : ∀ θ : Site l → ℝ, ∑ j, θ j ^ 2 = 1 →
      wNorm 4 d.mass (fun y => (K x y : ℂ) *
        (d.C *ᵥ fun u => (∑ j, (θ j : ℂ) * d.ξ j u) * z u) y) ≤ M ^ fourthTests_N a q := by
    intro θ hθ
    have hgz : ∀ u, K x u * ‖(∑ j, (θ j : ℂ) * d.ξ j u) * z u‖ ≤ M ^ (1 + a + (q + a)) := by
      intro u
      rw [norm_mul, mul_left_comm, ← hpow, ← hpow, hMs]
      exact mul_le_mul ((hgsup θ hθ u).trans (mul_le_mul_of_nonneg_right hMC₀ hP0.le)) (hKz u)
        (mul_nonneg (hK0 _ _) (norm_nonneg _)) (mul_nonneg hM0.le hP0.le)
    refine (hnorm _ _ (hCw' _ _ hgz)).trans (hmono ?_)
    unfold fourthTests_N
    linarith
  -- the field part with the full weight
  have hCwM : Cw * (1 + Real.log M) ≤ M := by
    have h1 : Real.log M ≤ 2 * Real.sqrt M := by
      have := Real.log_le_rpow_div hM0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at this
      linarith
    have h2 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1'
    have h3 : 3 * Cw ≤ Real.sqrt M := by
      rw [Real.le_sqrt (by linarith) hM0.le]
      nlinarith
    have h4 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0.le
    calc Cw * (1 + Real.log M) ≤ Cw * (3 * Real.sqrt M) :=
          mul_le_mul_of_nonneg_left (by linarith) hCw.le
      _ = 3 * Cw * Real.sqrt M := by ring
      _ ≤ Real.sqrt M * Real.sqrt M := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      _ = M := h4
  have hu1 : ∀ y, ∑ j, ‖d.u j y‖ ^ 2 ≤ Cw := fun y =>
    (hu y).trans (mul_le_of_le_one_right hCw.le hε1)
  have hu2 : ∀ j y, ‖d.u j y‖ ≤ Real.sqrt Cw := fun j y => by
    refine Real.le_sqrt_of_sq_le ?_
    exact (Finset.single_le_sum (f := fun j => ‖d.u j y‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (hu1 y)
  have hsCw : Real.sqrt Cw ≤ Cw + 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hBent : ∀ u v, ‖d.B u v‖ ≤ M ^ (a + 1) * ‖d.C u v‖ := by
    intro u v
    have e : d.B u v = d.C u v * ((∑ j, d.u j u * d.u j v) -
        (∑ j, d.Zdir j u * d.u j v) - ∑ j, d.u j u * d.Zdir j v) := by
      simp only [RespData.B, Matrix.sum_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul]
      rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hZ1 : ∑ j, d.Zdir j u * d.u j v =
        ((1 / Real.sqrt (d.m * d.mass u) : ℝ) : ℂ) * d.u u v := by
      simp only [RespData.Zdir, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hZ2 : ∑ j, d.u j u * d.Zdir j v =
        d.u v u * ((1 / Real.sqrt (d.m * d.mass v) : ℝ) : ℂ) := by
      simp only [RespData.Zdir, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h1 : ‖∑ j, d.u j u * d.u j v‖ ≤ Cw := by
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ j ∈ (Finset.univ : Finset (Site l)), ‖d.u j u * d.u j v‖ ≤
          (‖d.u j u‖ ^ 2 + ‖d.u j v‖ ^ 2) / 2 := fun j _ => by
        rw [norm_mul]
        nlinarith [sq_nonneg (‖d.u j u‖ - ‖d.u j v‖)]
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith [hu1 u, hu1 v]
    have h3 : ∀ u' v' : Site l, 1 / Real.sqrt (d.m * d.mass v') * ‖d.u v' u'‖ ≤
        P * Real.sqrt Cw := fun u' v' =>
      mul_le_mul (hsqm v') (hu2 v' u') (norm_nonneg _) hP0.le
    have h4 : ‖∑ j, d.Zdir j u * d.u j v‖ ≤ P * Real.sqrt Cw := by
      rw [hZ1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact h3 v u
    have h5 : ‖∑ j, d.u j u * d.Zdir j v‖ ≤ P * Real.sqrt Cw := by
      rw [hZ2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
      exact h3 u v
    rw [e, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h4)) h5).trans ?_
    have h6 : Cw + 2 * Real.sqrt Cw ≤ M := by nlinarith
    have h7 : 1 ≤ P := h1s a ha.le
    have h8 : Cw ≤ P * Cw := le_mul_of_one_le_left hCw.le h7
    calc Cw + P * Real.sqrt Cw + P * Real.sqrt Cw ≤ P * (Cw + 2 * Real.sqrt Cw) := by
          nlinarith
      _ ≤ P * M := mul_le_mul_of_nonneg_left h6 hP0.le
      _ = M ^ (a + 1) := by rw [hP, ← hpow, hMs]
  have hVz : ∀ u, K x u * ‖(d.Vc *ᵥ z) u‖ ≤ M ^ (3 * a + 2 * q + 2) := by
    intro u
    have e : (d.Vc *ᵥ z) u = d.v u * z u + (d.B *ᵥ z) u := by
      simp [RespData.Vc, add_mulVec, mulVec_diagonal]
    have h1 : K x u * ‖d.v u * z u‖ ≤ M ^ (3 * a + 2 * q + 1) := by
      rw [norm_mul, mul_left_comm]
      have h2 : ‖d.v u‖ ≤ M := by
        refine (hv u).trans (le_trans ?_ hCwM)
        refine mul_le_of_le_one_right (mul_nonneg hCw.le ?_) hsε
        linarith [Real.log_nonneg hM1']
      refine (mul_le_mul h2 (hKz u) (mul_nonneg (hK0 _ _) (norm_nonneg _)) hM0.le).trans ?_
      calc M * M ^ (q + a) = M ^ (1 + (q + a)) := by rw [← hpow 1 (q + a), hMs]
        _ ≤ _ := hmono (by linarith)
    have h3 : K x u * ‖(d.B *ᵥ z) u‖ ≤ M ^ (3 * a + 2 * q + 1) := by
      refine (fourthTests_conj hK0 hKs hKm (hpos (a + 1)).le hBent hKC' x z hKz u).trans ?_
      calc (Fintype.card (Site l) : ℝ) * M ^ (a + 1) * M ^ q * M ^ (q + a)
          ≤ P * M ^ (a + 1) * M ^ q * M ^ (q + a) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard (hpos _).le) (hpos _).le) (hpos _).le
        _ = M ^ (3 * a + 2 * q + 1) := by
            rw [hP, hpow, hpow, hpow]
            congr 1
            ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hK0 x u)).trans ?_
    rw [mul_add]
    refine (add_le_add h1 h3).trans ?_
    have h4 : M ^ (3 * a + 2 * q + 2) = M * M ^ (3 * a + 2 * q + 1) := by
      rw [show 3 * a + 2 * q + 2 = 1 + (3 * a + 2 * q + 1) by ring, ← hpow 1, hMs]
    rw [h4]
    nlinarith [hpos (3 * a + 2 * q + 1)]
  have hEfull1 : wNorm 4 d.mass (fun y => (K x y : ℂ) * (d.C *ᵥ (d.Vc *ᵥ z)) y) ≤
      M ^ fourthTests_N a q := by
    refine (hnorm _ _ (hCw' _ _ hVz)).trans (hmono ?_)
    unfold fourthTests_N
    linarith
  have hEfull2 : ∑ j, wNorm 4 d.mass (fun y => (K x y : ℂ) *
      (d.C *ᵥ fun u => d.u j u * z u) y) ^ 2 ≤ (M ^ fourthTests_N a q) ^ 2 := by
    have huz : ∀ j u, K x u * ‖d.u j u * z u‖ ≤ M ^ (1 + (q + a)) := by
      intro j u
      rw [norm_mul, mul_left_comm, ← hpow 1 (q + a), hMs]
      refine mul_le_mul ((hu2 j u).trans (hsCw.trans ?_)) (hKz u)
        (mul_nonneg (hK0 _ _) (norm_nonneg _)) hM0.le
      nlinarith
    have h1 : ∀ j, wNorm 4 d.mass (fun y => (K x y : ℂ) *
        (d.C *ᵥ fun u => d.u j u * z u) y) ^ 2 ≤ (M ^ (a / 2 + (a + q + (1 + (q + a))))) ^ 2 :=
      fun j => pow_le_pow_left₀ (fourthTests_wNorm_nonneg 4 hc0 _)
        (hnorm _ _ (hCw' _ _ (huz j))) 2
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans ?_
    rw [hP, sq, sq, hpow, hpow, hpow]
    refine hmono ?_
    unfold fourthTests_N
    linarith
  -- interpolation
  have hKx : ∀ y, 0 ≤ K x y := hK0 x
  have hMN : 0 ≤ (M ^ fourthTests_N a q) ^ α := Real.rpow_nonneg (hpos _).le _
  have hT4 : T ^ (-(1 / (2 * ((2 : ℕ) : ℝ)))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have hT40 : 0 ≤ T ^ (-(1 / (2 * ((2 : ℕ) : ℝ)))) := Real.rpow_nonneg (by linarith) _
  have h24 : (2 * ((2 : ℕ) : ℝ)) = 4 := by norm_num
  constructor
  · set U := Cm * C₀ * (J / d.m) ^ (1 / 6 : ℝ) * J ^ (1 / 4 : ℝ) with hU
    have hU0 : 0 ≤ U := by
      have := Real.rpow_nonneg (div_nonneg hJ00 hm.le) (1 / 6 : ℝ)
      have := Real.rpow_nonneg hJ00 (1 / 4 : ℝ)
      positivity
    have hR : 0 ≤ W * U ^ (1 - α) * (M ^ fourthTests_N a q) ^ α :=
      mul_nonneg (mul_nonneg hW (Real.rpow_nonneg hU0 _)) hMN
    unfold colD
    have hne : Nonempty {θ : Site l → ℝ // ∑ j, θ j ^ 2 = 1} :=
      ⟨⟨Pi.single x 1, by simp [Pi.single_apply]⟩⟩
    refine (mul_le_of_le_one_left ?_ hT4).trans (ciSup_le fun θ => ?_)
    · exact Real.iSup_nonneg fun θ => fourthTests_wNorm_nonneg _ hc0 _
    rw [h24]
    refine (fourthTests_interp hc _ hW hα hα1 hKx hb0 hb).trans ?_
    have h1 : wNorm 4 d.mass (d.C *ᵥ fun u => (∑ j, (θ.val j : ℂ) * d.ξ j u) * z u) ≤ U := by
      refine (fourthTests_D0 hCm hC00 d hd hMix _ (hξ θ.val θ.property) x).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε0 hεJ (by norm_num))
        (mul_nonneg hCm.le hC00.le)) (Real.rpow_le_rpow hJ0 hJ (by norm_num))
        (Real.rpow_nonneg hJ0 _) ?_
      exact mul_nonneg (mul_nonneg hCm.le hC00.le) (Real.rpow_nonneg (div_nonneg hJ00 hm.le) _)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (fourthTests_wNorm_nonneg 4 hc0 _) h1 (by linarith)) hW) (Real.rpow_le_rpow
      (fourthTests_wNorm_nonneg 4 hc0 _) (hDfull θ.val θ.property) hα.le)
      (Real.rpow_nonneg (fourthTests_wNorm_nonneg 4 hc0 _) _)
      (mul_nonneg hW (Real.rpow_nonneg hU0 _))
  · set U := (2 * d.m * (J / d.m) ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (J / d.m) *
      (2 * Cw * (1 + Real.log M) + Real.sqrt Cw) with hU
    have hF : 0 ≤ 2 * Cw * (1 + Real.log M) + Real.sqrt Cw := by
      have : 0 ≤ Cw * (1 + Real.log M) :=
        mul_nonneg hCw.le (by linarith [Real.log_nonneg hM1'])
      linarith [Real.sqrt_nonneg Cw]
    have h2m : ∀ t : ℝ, 0 ≤ t → 0 ≤ 2 * d.m * t ^ (1 / 3 : ℝ) := fun t ht => by
      have := Real.rpow_nonneg ht (1 / 3 : ℝ)
      positivity
    have hU0 : 0 ≤ U := mul_nonneg (mul_nonneg (Real.rpow_nonneg
      (h2m _ (div_nonneg hJ00 hm.le)) _) (Real.sqrt_nonneg _)) hF
    obtain ⟨h1, h2⟩ := fourthTests_E0 hCw hM1 d hd hmix4 hu hv hB x
    have hUU : (2 * d.m * ε ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt ε *
        (2 * Cw * (1 + Real.log M) + Real.sqrt Cw) ≤ U := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow (h2m _ hε0) ?_
        (by norm_num)) (Real.sqrt_le_sqrt hεJ) (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (h2m _ (div_nonneg hJ00 hm.le)) _)) hF
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε0 hεJ (by norm_num)) (by linarith)
    have hUU0 : 0 ≤ (2 * d.m * ε ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt ε *
        (2 * Cw * (1 + Real.log M) + Real.sqrt Cw) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (h2m _ hε0) _) (Real.sqrt_nonneg _)) hF
    set R := W * U ^ (1 - α) * (M ^ fourthTests_N a q) ^ α with hRdef
    have hR : 0 ≤ R := mul_nonneg (mul_nonneg hW (Real.rpow_nonneg hU0 _)) hMN
    have hA : wNorm 4 d.mass (fun y => (b y : ℂ) * (d.C *ᵥ (d.Vc *ᵥ z)) y) ≤ R := by
      refine (fourthTests_interp hc _ hW hα hα1 hKx hb0 hb).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (fourthTests_wNorm_nonneg 4 hc0 _) (h1.trans hUU) (by linarith)) hW) (Real.rpow_le_rpow
        (fourthTests_wNorm_nonneg 4 hc0 _) hEfull1 hα.le)
        (Real.rpow_nonneg (fourthTests_wNorm_nonneg 4 hc0 _) _)
        (mul_nonneg hW (Real.rpow_nonneg hU0 _))
    have hBB : Real.sqrt (∑ j, wNorm 4 d.mass
        (fun y => (b y : ℂ) * (d.C *ᵥ fun u => d.u j u * z u) y) ^ 2) ≤ R := by
      rw [Real.sqrt_le_left hR]
      refine (fourthTests_interp_sum hc _ hW hα hα1 hKx hb0 hb).trans ?_
      have hS1 : ∑ j, wNorm 4 d.mass (d.C *ᵥ fun u => d.u j u * z u) ^ 2 ≤ U ^ 2 :=
        h2.trans (pow_le_pow_left₀ hUU0 hUU 2)
      have e : ∀ t s : ℝ, 0 ≤ t → (t ^ 2) ^ s = (t ^ s) ^ 2 := fun t s ht => by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht, ← Real.rpow_natCast (t ^ s) 2,
          ← Real.rpow_mul ht, mul_comm]
      have h3 := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => sq_nonneg _) hS1
        (show 0 ≤ 1 - α by linarith)
      have h4 := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => sq_nonneg _) hEfull2 hα.le
      rw [e _ _ hU0] at h3
      rw [e _ _ (hpos _).le] at h4
      rw [hRdef, mul_pow, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (Real.rpow_nonneg
        (Finset.sum_nonneg fun j _ => sq_nonneg _) _) (sq_nonneg _)) (sq_nonneg _)
    unfold colE
    rw [h24]
    refine (mul_le_of_le_one_left (add_nonneg (fourthTests_wNorm_nonneg _ hc0 _)
      (Real.sqrt_nonneg _)) (h24 ▸ hT4)).trans ?_
    refine (add_le_add hA hBB).trans (le_of_eq ?_)
    rw [hRdef]
    ring

/-- The error terms of (8.3) [eq-A11-11-428] for the weights `b_y = (δ_nρ_xy)^n`, `n ≤ n_max`, of
the column moments of §14.8 of Proposition 8 [wa:prop]. From the bound of `Z_h` of (14.11)
[wa:high] at `R = 1` and `J₀ ≤ J`, uniformly in the side and the state:
`D_b ≤ 𝔪^{−1/12}` and `E_b ≤ 𝔪^{−1/4}`. -/
theorem fourthTests_err (C₀ a Ab J δR ζm bS DS : ℝ) (lmax : ℕ) (δ : ℕ → ℝ) (hC₀ : 1 ≤ C₀)
    (ha : 0 < a) (hAb : 0 < Ab) (hJ : 0 < J) (hδR : 0 < δR) (hζm : 0 < ζm) (hbS : 0 < bS)
    (hbS1 : bS ≤ 1) (hDS : 0 ≤ DS) (hδ : ∀ n, 0 ≤ δ n) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ (l : ℕ) [NeZero l] (d : RespData l) (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 →
      𝔪 ≤ 𝔟 ^ Ab → RootState d → InvBound d C₀ → PolySize d 𝔟 a → d.J 0 ≤ J →
      𝔪 ^ (9 / 10 : ℝ) ≤ d.m → d.β ≤ 1 →
      (∑ u, ∑ v, rowH δR ζm bS (rDist d 1 u v) ^ 2 * ‖d.C u v‖ ^ 2) / ((l : ℝ) ^ 2 * d.β) ≤
        𝔪 ^ (DS + 4) →
      ∀ n ≤ lmax, ∀ (x : Site l) (T : ℝ), 1 ≤ T →
        colD d 2 (fun z => (δ n * d.rho x z) ^ n) x T ≤ 𝔪 ^ (-(1 / 12 : ℝ)) ∧
          colE d 2 (fun z => (δ n * d.rho x z) ^ n) x T ≤ 𝔪 ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨Cm, Cw, Ke, hCm, hCw, hKe, hdet⟩ := fourthTests_err_det C₀ a hC₀ ha
  set q : ℝ := Ab * (DS + 4) + a with hq_def
  have hq0 : 0 ≤ q := add_nonneg (mul_nonneg hAb.le (by linarith)) ha.le
  set N : ℝ := fourthTests_N a q with hN_def
  have hN4 : 4 ≤ N := by
    simp only [hN_def, fourthTests_N]
    linarith
  set α : ℝ := 1 / (120 * N) with hα_def
  have hα0 : 0 < α := by
    rw [hα_def]
    exact one_div_pos.2 (by linarith)
  have hα480 : α ≤ 1 / 480 := by
    rw [hα_def]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hNα : 2 * N * α = 1 / 60 := by
    have : (0 : ℝ) < N := by linarith
    rw [hα_def]
    field_simp
    ring
  obtain ⟨W, hW1, hW⟩ := fourthTests_pow_exp δ hδ (mul_pos hδR hζm) hbS hα0 lmax
  have hev : ∀ (K s : ℝ), 0 < s → ∀ᶠ 𝔪 : ℝ in atTop, K ≤ 𝔪 ^ s := fun K s hs =>
    (tendsto_rpow_atTop hs).eventually_ge_atTop K
  have hCm0 : 0 < C₀ := by linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (Ab * Real.log Ke),
    hev J (9 / 10) (by norm_num), hev (Cm * C₀ * J ^ (5 / 12 : ℝ)) (1 / 100) (by norm_num),
    hev W (1 / 30) (by norm_num), hev (2 * W) (1 / 100) (by norm_num),
    hev ((2 : ℝ) ^ (1 / 4 : ℝ) * J ^ (7 / 12 : ℝ) * (802 * Cw + Real.sqrt Cw)) (3 / 200)
      (by norm_num)] with 𝔪 h2𝔪 hlog hJ9 hcD hW30 hW100 hcE
  intro l _ d 𝔟 h𝔟 h𝔟2 h𝔪𝔟 hd hinv hsize hJd hm9 hβ1 hZ n hn x T hT
  have h1 : (1 : ℝ) ≤ 𝔪 := one_le_two.trans h2𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hKe0 : 0 < Ke := by linarith
  have hKe𝔟 : Ke ≤ 𝔟 := by
    have h2 := Real.log_le_log h𝔪0 h𝔪𝔟
    rw [Real.log_rpow h𝔟] at h2
    exact (Real.log_le_log_iff hKe0 h𝔟).1 (le_of_mul_le_mul_left (hlog.trans h2) hAb)
  have h𝔟1 : 1 ≤ 𝔟 := by linarith
  have hm : 0 < d.m := hd.2.1
  have hβ : 0 < d.β := hd.1
  have hJm : J ≤ d.m := hJ9.trans hm9
  -- the weight from `Z_h`
  set K : Site l → Site l → ℝ := fun u v => rowH δR ζm bS (d.rho u v) with hK_def
  have hK0 : ∀ u v, 0 ≤ K u v := fun u v => (Real.exp_pos _).le
  have hKs : ∀ u v, K u v = K v u := fun u v => by
    simp only [hK_def, fourth_rho_comm d u v]
  have hKm : ∀ u v w, K u w ≤ K u v * K v w := fun u v w =>
    fourthTests_rowH_submul d hδR.le hζm.le hbS.le hbS1 u v w
  have hcard : (l : ℝ) ^ 2 ≤ 𝔟 ^ a := by
    rw [← stb_card]
    exact hsize.1
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hKC : ∀ u v, K u v * ‖d.C u v‖ ≤ 𝔟 ^ q := by
    intro u v
    have hZ' : ∑ u, ∑ v, K u v ^ 2 * ‖d.C u v‖ ^ 2 ≤ 𝔪 ^ (DS + 4) * ((l : ℝ) ^ 2 * d.β) := by
      have h := (div_le_iff₀ (mul_pos (pow_pos hl0 2) hβ)).1 hZ
      simpa only [rDist, div_one, ← hK_def] using h
    have hone : (K u v * ‖d.C u v‖) ^ 2 ≤ ∑ u, ∑ v, K u v ^ 2 * ‖d.C u v‖ ^ 2 := by
      rw [mul_pow]
      refine le_trans ?_ (Finset.single_le_sum (f := fun u => ∑ v, K u v ^ 2 * ‖d.C u v‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ u))
      exact Finset.single_le_sum (f := fun v => K u v ^ 2 * ‖d.C u v‖ ^ 2)
        (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ v)
    have h𝔪q : 𝔪 ^ (DS + 4) ≤ 𝔟 ^ (Ab * (DS + 4)) := by
      rw [Real.rpow_mul h𝔟.le]
      exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith)
    have h2 : (K u v * ‖d.C u v‖) ^ 2 ≤ (𝔟 ^ q) ^ 2 := by
      refine hone.trans (hZ'.trans ?_)
      have h3 : (l : ℝ) ^ 2 * d.β ≤ 𝔟 ^ a :=
        (mul_le_of_le_one_right (sq_nonneg _) hβ1).trans hcard
      refine (mul_le_mul h𝔪q h3 (mul_nonneg (sq_nonneg _) hβ.le)
        (Real.rpow_nonneg h𝔟.le _)).trans ?_
      rw [← Real.rpow_add h𝔟, ← hq_def, sq]
      exact le_mul_of_one_le_right (Real.rpow_nonneg h𝔟.le _) (Real.one_le_rpow h𝔟1 hq0)
    exact (pow_le_pow_iff_left₀ (mul_nonneg (hK0 _ _) (norm_nonneg _))
      (Real.rpow_nonneg h𝔟.le _) two_ne_zero).1 h2
  -- the weight of the column moment
  set b : Site l → ℝ := fun z => (δ n * d.rho x z) ^ n with hb_def
  have hb0 : ∀ y, 0 ≤ b y := fun y => pow_nonneg (mul_nonneg (hδ n) (fourth_rho_nonneg d x y)) _
  have hbK : ∀ y, b y ≤ W * K x y ^ α := by
    intro y
    refine (hW n hn (d.rho x y) (fourth_rho_nonneg d x y)).trans (le_of_eq ?_)
    simp only [hK_def, rowH]
    rw [← Real.exp_mul, mul_comm α]
  obtain ⟨hD, hE⟩ := hdet l d 𝔟 J q K hd hinv hsize hKe𝔟 hJd hJm hq0 hK0 hKs hKm hKC x b W α T
    (by linarith) hα0 (by linarith) hT hb0 hbK
  rw [← hN_def] at hD hE
  -- the powers of `𝔪`
  have hpw : ∀ s t : ℝ, 𝔪 ^ s * 𝔪 ^ t = 𝔪 ^ (s + t) := fun s t => (Real.rpow_add h𝔪0 s t).symm
  have hmono : ∀ {s t : ℝ}, s ≤ t → 𝔪 ^ s ≤ 𝔪 ^ t := fun h =>
    Real.rpow_le_rpow_of_exponent_le h1 h
  have hpos : ∀ s : ℝ, 0 < 𝔪 ^ s := fun s => Real.rpow_pos_of_pos h𝔪0 s
  have hMN : (𝔟 ^ N) ^ α ≤ 𝔪 ^ (1 / 60 : ℝ) := by
    have h2 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by
      refine h𝔟2.trans ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2𝔪) h𝔪0.le
    have h3 : 𝔟 ^ N ≤ 𝔪 ^ (2 * N) := by
      rw [Real.rpow_mul h𝔪0.le]
      exact Real.rpow_le_rpow h𝔟.le h2 (by linarith)
    refine (Real.rpow_le_rpow (Real.rpow_nonneg h𝔟.le _) h3 hα0.le).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔪0.le, hNα]
  have hMN0 : 0 ≤ (𝔟 ^ N) ^ α := Real.rpow_nonneg (Real.rpow_nonneg h𝔟.le _) _
  have hm13 : ∀ s : ℝ, 0 ≤ s → d.m ^ (-s) ≤ 𝔪 ^ (-((9 / 10) * s)) := by
    intro s hs
    rw [show -((9 / 10) * s) = (9 / 10) * (-s) by ring, Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_nonpos (hpos _) hm9 (neg_nonpos.2 hs)
  -- the noise bound
  set UD : ℝ := Cm * C₀ * (J / d.m) ^ (1 / 6 : ℝ) * J ^ (1 / 4 : ℝ) with hUD_def
  have hUD0 : 0 ≤ UD := by
    have := Real.rpow_nonneg (div_nonneg hJ.le hm.le) (1 / 6 : ℝ)
    have := Real.rpow_nonneg hJ.le (1 / 4 : ℝ)
    positivity
  have hUD : UD ≤ 𝔪 ^ (-(7 / 50 : ℝ)) := by
    have e : UD = (Cm * C₀ * J ^ (5 / 12 : ℝ)) * d.m ^ (-(1 / 6) : ℝ) := by
      rw [hUD_def, Real.div_rpow hJ.le hm.le, Real.rpow_neg hm.le,
        show (5 / 12 : ℝ) = 1 / 6 + 1 / 4 by norm_num, Real.rpow_add hJ]
      ring
    have h2 := hm13 (1 / 6) (by norm_num)
    rw [e]
    refine (mul_le_mul hcD h2 (Real.rpow_nonneg hm.le _) (hpos _).le).trans ?_
    rw [hpw]
    exact hmono (by norm_num)
  -- the drift bound
  set UE : ℝ := (2 * d.m * (J / d.m) ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (J / d.m) *
    (2 * Cw * (1 + Real.log 𝔟) + Real.sqrt Cw) with hUE_def
  have hlog𝔟 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1
  have hF0 : 0 ≤ 2 * Cw * (1 + Real.log 𝔟) + Real.sqrt Cw := by
    have : 0 ≤ Cw * (1 + Real.log 𝔟) := mul_nonneg hCw.le (by linarith)
    linarith [Real.sqrt_nonneg Cw]
  have hF : 2 * Cw * (1 + Real.log 𝔟) + Real.sqrt Cw ≤
      (802 * Cw + Real.sqrt Cw) * 𝔪 ^ (1 / 200 : ℝ) := by
    have h200 : 1 ≤ 𝔪 ^ (1 / 200 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have h2 : Real.log 𝔟 ≤ 400 * 𝔪 ^ (1 / 200 : ℝ) := by
      have h3 := Real.log_le_rpow_div h𝔟.le (show (0 : ℝ) < 1 / 200 by norm_num)
      have h4 : 𝔟 ^ (1 / 200 : ℝ) ≤ 2 * 𝔪 ^ (1 / 200 : ℝ) := by
        refine (Real.rpow_le_rpow h𝔟.le h𝔟2 (by norm_num)).trans ?_
        rw [Real.mul_rpow (by norm_num) h𝔪0.le]
        refine mul_le_mul_of_nonneg_right ?_ (hpos _).le
        have h5 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
          (show (1 / 200 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at h5
      have e : 𝔟 ^ (1 / 200 : ℝ) / (1 / 200) = 200 * 𝔟 ^ (1 / 200 : ℝ) := by ring
      linarith
    have h6 := mul_le_mul_of_nonneg_left h2 hCw.le
    have h7 := mul_le_mul_of_nonneg_left h200 hCw.le
    have h8 := mul_le_mul_of_nonneg_left h200 (Real.sqrt_nonneg Cw)
    nlinarith
  have hUE0 : 0 ≤ UE := by
    have h2 : 0 ≤ 2 * d.m * (J / d.m) ^ (1 / 3 : ℝ) := by
      have := Real.rpow_nonneg (div_nonneg hJ.le hm.le) (1 / 3 : ℝ)
      positivity
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h2 _) (Real.sqrt_nonneg _)) hF0
  have hUE : UE ≤ 𝔪 ^ (-(7 / 25 : ℝ)) := by
    have hε0 : 0 < J / d.m := div_pos hJ hm
    have e : (2 * d.m * (J / d.m) ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) * Real.sqrt (J / d.m) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * J ^ (7 / 12 : ℝ) * d.m ^ (-(1 / 3) : ℝ) := by
      have e1 : ((J / d.m) ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) * (J / d.m) ^ (1 / 2 : ℝ) =
          J ^ (7 / 12 : ℝ) / d.m ^ (7 / 12 : ℝ) := by
        rw [← Real.rpow_mul hε0.le, ← Real.rpow_add hε0, ← Real.div_rpow hJ.le hm.le]
        norm_num
      have e2 : d.m ^ (1 / 4 : ℝ) / d.m ^ (7 / 12 : ℝ) = d.m ^ (-(1 / 3) : ℝ) := by
        rw [← Real.rpow_sub hm]
        norm_num
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (mul_nonneg zero_le_two hm.le)
        (Real.rpow_nonneg hε0.le _), Real.mul_rpow zero_le_two hm.le, mul_assoc, e1, ← e2]
      ring
    rw [hUE_def, e]
    have h2 := hm13 (1 / 3) (by norm_num)
    have h3 : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * J ^ (7 / 12 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hJ.le _)
    calc (2 : ℝ) ^ (1 / 4 : ℝ) * J ^ (7 / 12 : ℝ) * d.m ^ (-(1 / 3) : ℝ) *
          (2 * Cw * (1 + Real.log 𝔟) + Real.sqrt Cw)
        ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * J ^ (7 / 12 : ℝ) * 𝔪 ^ (-((9 / 10) * (1 / 3)) : ℝ) *
            ((802 * Cw + Real.sqrt Cw) * 𝔪 ^ (1 / 200 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 h3) hF hF0 (mul_nonneg h3 (hpos _).le)
      _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * J ^ (7 / 12 : ℝ) * (802 * Cw + Real.sqrt Cw)) *
            (𝔪 ^ (-((9 / 10) * (1 / 3)) : ℝ) * 𝔪 ^ (1 / 200 : ℝ)) := by ring
      _ ≤ 𝔪 ^ (3 / 200 : ℝ) *
            (𝔪 ^ (-((9 / 10) * (1 / 3)) : ℝ) * 𝔪 ^ (1 / 200 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcE (mul_nonneg (hpos _).le (hpos _).le)
      _ = 𝔪 ^ (-(7 / 25 : ℝ)) := by
          rw [hpw, hpw]
          norm_num
  constructor
  · refine hD.trans ?_
    have h2 : UD ^ (1 - α) ≤ 𝔪 ^ (-(7 / 50) * (1 - α)) := by
      rw [Real.rpow_mul h𝔪0.le]
      exact Real.rpow_le_rpow hUD0 hUD (by linarith)
    refine (mul_le_mul (mul_le_mul hW30 h2 (Real.rpow_nonneg hUD0 _) (hpos _).le) hMN hMN0
      (mul_nonneg (hpos _).le (hpos _).le)).trans ?_
    rw [hpw, hpw]
    refine hmono ?_
    linarith
  · refine hE.trans ?_
    have h2 : UE ^ (1 - α) ≤ 𝔪 ^ (-(7 / 25) * (1 - α)) := by
      rw [Real.rpow_mul h𝔪0.le]
      exact Real.rpow_le_rpow hUE0 hUE (by linarith)
    refine (mul_le_mul (mul_le_mul hW100 h2 (Real.rpow_nonneg hUE0 _) (hpos _).le) hMN hMN0
      (mul_nonneg (hpos _).le (hpos _).le)).trans ?_
    rw [hpw, hpw]
    refine hmono ?_
    linarith

/-! ### The observables and the node condition -/

/-- The constants of the tests of §14.8 of Proposition 8 [wa:prop]: `B_*`, `K₀`, the bound `J` of
`J₀` over a stage, `D_*`, the rates `δ_R, ζ_-, b` of `h` and the largest order `l_max`. -/
structure FourthTests_Cst where
  /-- The constant `B_*` of the second tier. -/
  Bs : ℝ
  /-- The displacement constant `K₀`. -/
  K₀ : ℝ
  /-- The bound of `J₀` under the stop. -/
  J : ℝ
  /-- The exponent `D_*`. -/
  DS : ℝ
  /-- The rate `δ_R` of `h(r) = exp((δ_Rζr)^b)`. -/
  δR : ℝ
  /-- The lower bound `ζ_-` of `ζ`. -/
  ζm : ℝ
  /-- The exponent `b` of `h`. -/
  bS : ℝ
  /-- The largest order of the fourth tests. -/
  lmax : ℕ

/-- The sign conditions of the constants. -/
def FourthTests_Cst.OK (p : FourthTests_Cst) : Prop :=
  0 ≤ p.Bs ∧ 0 < p.J ∧ 0 ≤ p.DS ∧ 0 < p.δR ∧ 0 < p.ζm ∧ 0 < p.bS ∧ p.bS ≤ 1

/-- The weight constants of the observables: `1` at the order `0` (the column moment `∫D² dc`) and
`δ_l` at the orders `l ≥ 1`. -/
def fourthTests_delta (Bs K₀ : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else fourth_delta Bs K₀ n

/-- `0 < δ ≤ 1` for the weight constants of the observables. -/
theorem fourthTests_delta_mem {Bs : ℝ} (hBs : 0 ≤ Bs) (K₀ : ℝ) (n : ℕ) :
    0 < fourthTests_delta Bs K₀ n ∧ fourthTests_delta Bs K₀ n ≤ 1 := by
  unfold fourthTests_delta
  split_ifs
  · exact ⟨one_pos, le_rfl⟩
  · exact ⟨fourth_delta_pos hBs K₀ n, fourth_delta_le_one hBs K₀ n⟩

/-- The factor `κ` with `1 + κβ = B₄(s)` of (14.12) [wa:decline] at `β = Y²e^{−s}/𝔪`. -/
def fourthTests_kappa (𝔪 Y j₀ : ℝ) : ℝ := 𝔪 ^ (0.01 : ℝ) * Real.exp j₀ / (Y ^ 2 * (1 / 𝔪))

/-- The observables of §14.8: `∫D_xz² dc_z` (order `0`) and
`∫(δ_lρ_xz)^{4l}D_xz² dc_z / (1 + κβ)`, `100 ≤ l ≤ l_max`, read at the local state. -/
def fourthTests_list (l : ℕ) [NeZero l] (p : FourthTests_Cst) (κ : ℝ) :
    List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
  (insert 0 (Finset.Icc 100 p.lmax)).toList.map fun n _ d =>
    fourthStep_obs (fourthTests_delta p.Bs p.K₀ n) n (if n = 0 then 0 else κ) d

/-- There are at most `l_max + 1` observables. -/
theorem fourthTests_list_length (p : FourthTests_Cst) (κ : ℝ) :
    (fourthTests_list l p κ).length ≤ p.lmax + 1 := by
  rw [fourthTests_list, List.length_map, Finset.length_toList]
  refine (Finset.card_insert_le _ _).trans ?_
  rw [Nat.card_Icc]
  omega

/-- The observables are the column moment and the weighted column moments of the orders
`100 ≤ n ≤ l_max`. -/
theorem fourthTests_list_mem {p : FourthTests_Cst} {κ : ℝ}
    {X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ} (hX : X ∈ fourthTests_list l p κ) :
    ∃ n : ℕ, (n = 0 ∨ 100 ≤ n ∧ n ≤ p.lmax) ∧ X = fun _ d =>
      fourthStep_obs (fourthTests_delta p.Bs p.K₀ n) n (if n = 0 then 0 else κ) d := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hX
  rcases Finset.mem_insert.1 (Finset.mem_toList.1 hn) with h | h
  · exact ⟨n, Or.inl h, rfl⟩
  · exact ⟨n, Or.inr (Finset.mem_Icc.1 h), rfl⟩

/-- The weighted column moment of a data family is measurable when its mass, width and matrices
are. -/
private theorem fourthTests_meas_V (mm β δ : ℝ) (n : ℕ) (a : Site l) :
    Measurable fun q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) =>
      fourthStep_V δ n ⟨mm, β, q.1, q.2⟩ a := by
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨mm, β, q.1, q.2⟩
  have hν : Measurable fun q => (d q).ν := measurable_snd
  have hG : Measurable fun q => (d q).G := measurable_fst
  have hy : ∀ x, Measurable fun q => (d q).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hmass : ∀ x, Measurable fun q => (d q).mass x := fun x => by
    have e : ∀ q, (d q).mass x = β / mm * (d q).y x ^ 2 := fun _ => rfl
    simp only [e]
    exact ((hy x).pow_const 2).const_mul _
  have hsy : ∀ x, Measurable fun q => ((Real.sqrt ((d q).y x) : ℝ) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (hy x))
  have hC : ∀ x z, Measurable fun q => (d q).C x z := fun x z => by
    have e : ∀ q, (d q).C x z = (β : ℂ) * (Real.sqrt ((d q).y x) : ℂ) * (d q).G x z *
        (Real.sqrt ((d q).y z) : ℂ) := fun _ => rfl
    simp only [e]
    exact ((measurable_const.mul (hsy x)).mul (stp_meas_matrix.1 hG x z)).mul (hsy z)
  have hD : ∀ x z, Measurable fun q => (d q).D x z := fun x z => by
    simp only [RespData.D]
    exact ((hC x z).norm.pow_const 2).div (((hmass x).const_mul _).mul (hmass z))
  change Measurable fun q => fourthStep_V δ n (d q) a
  refine Finset.measurable_sum _ fun z _ => ((hmass z).mul ?_).mul ((hD a z).pow_const 2)
  have e : ∀ q, (d q).rho a z = (torusDist a z : ℝ) * Real.sqrt (β / mm) := fun _ => rfl
  simp only [e]
  exact measurable_const

/-- The observables are Borel in the two states. -/
theorem fourthTests_list_borel (p : FourthTests_Cst) (κ : ℝ) :
    ∀ X ∈ fourthTests_list l p κ, stepTestProb_ObsBorel X := by
  intro X hX
  obtain ⟨n, -, rfl⟩ := fourthTests_list_mem hX
  refine stepTestProb_obsBorel_local
    (X := fourthStep_obs (fourthTests_delta p.Bs p.K₀ n) n (if n = 0 then 0 else κ)) fun mm β => ?_
  refine stp_meas_matrix.2 fun a b => ?_
  by_cases hab : a = b
  · subst hab
    simp only [fourthStep_obs, diagonal_apply_eq]
    exact Complex.measurable_ofReal.comp ((fourthTests_meas_V mm β _ n a).div_const _)
  · simp only [fourthStep_obs, diagonal_apply_ne _ hab]
    exact measurable_const

/-- The node condition of the stop of §14.8: `J₀ ≤ J`, `∫D_xyρ_xy dc ≤ max(1, K₀)`, the bound of
`Z_h` of (14.11) [wa:high] at `R = 1`, and the fourth tests at the level `B₄`. -/
def fourthTests_node (p : FourthTests_Cst) (𝔪 B4 : ℝ) (d : RespData l) : Prop :=
  d.J 0 ≤ p.J ∧ (∀ x, ∑ z, d.P x z * d.rho x z ≤ max 1 p.K₀) ∧
    (∑ u, ∑ v, rowH p.δR p.ζm p.bS (rDist d 1 u v) ^ 2 * ‖d.C u v‖ ^ 2) / ((l : ℝ) ^ 2 * d.β) ≤
      𝔪 ^ (p.DS + 4) ∧
    FourthLine d (fourth_delta p.Bs p.K₀) p.lmax B4 1

/-- The lines of the bundle give the node condition: `J₀ ≤ J`, the displacement line at `j = 1`, the
bound of `Z_h` with a factor `ζ ≥ ζ_-` and the fourth tests at a ratio `θ ≤ 1`. -/
theorem fourthTests_node_of (p : FourthTests_Cst) (hp : p.OK) {𝔪 B4 ζ θ : ℝ} {n₀ : ℕ}
    (d : RespData l) (hd : RootState d) (hJ : d.J 0 ≤ p.J) (hn₀ : 1 ≤ n₀)
    (hdis : DisplLine d 1 p.K₀ n₀ 1) (hζ : p.ζm ≤ ζ)
    (hZ : (∑ u, ∑ v, rowH p.δR ζ p.bS (rDist d 1 u v) ^ 2 * ‖d.C u v‖ ^ 2) /
      ((l : ℝ) ^ 2 * d.β) ≤ 𝔪 ^ (p.DS + 4))
    (h4 : FourthLine d (fourth_delta p.Bs p.K₀) p.lmax B4 θ) (hθ : θ ≤ 1) (hB4 : 0 ≤ B4) :
    fourthTests_node p 𝔪 B4 d := by
  obtain ⟨hP0, hrow, -⟩ := field_markov d hd
  refine ⟨hJ, fun x => fourth_displ_le d hn₀ hdis hP0 hrow x, le_trans ?_ hZ, fun l' h1 h2 x =>
    (h4 l' h1 h2 x).trans (mul_le_mul_of_nonneg_right hθ hB4)⟩
  have hβ : 0 < d.β := hd.1
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) hβ.le)
  refine fourthTests_rowH_mono hp.2.2.2.1.le hp.2.2.2.2.1.le hζ hp.2.2.2.2.2.1.le ?_
  rw [rDist, div_one]
  exact fourth_rho_nonneg d u v

/-- The node condition is measurable in the resolvent and the field at a fixed mass scale and
width. -/
private theorem fourthTests_meas_node (p : FourthTests_Cst) (𝔪 B4 mm β : ℝ) :
    MeasurableSet {q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
      fourthTests_node p 𝔪 B4 ⟨mm, β, q.1, q.2⟩} := by
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨mm, β, q.1, q.2⟩
  have hν : Measurable fun q => (d q).ν := measurable_snd
  have hG : Measurable fun q => (d q).G := measurable_fst
  have hy : ∀ x, Measurable fun q => (d q).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hmass : ∀ x, Measurable fun q => (d q).mass x := fun x => by
    have e : ∀ q, (d q).mass x = β / mm * (d q).y x ^ 2 := fun _ => rfl
    simp only [e]
    exact ((hy x).pow_const 2).const_mul _
  have hsy : ∀ x, Measurable fun q => ((Real.sqrt ((d q).y x) : ℝ) : ℂ) := fun x =>
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (hy x))
  have hC : ∀ x z, Measurable fun q => (d q).C x z := fun x z => by
    have e : ∀ q, (d q).C x z = (β : ℂ) * (Real.sqrt ((d q).y x) : ℂ) * (d q).G x z *
        (Real.sqrt ((d q).y z) : ℂ) := fun _ => rfl
    simp only [e]
    exact ((measurable_const.mul (hsy x)).mul (stp_meas_matrix.1 hG x z)).mul (hsy z)
  have hD : ∀ x z, Measurable fun q => (d q).D x z := fun x z => by
    simp only [RespData.D]
    exact ((hC x z).norm.pow_const 2).div (((hmass x).const_mul _).mul (hmass z))
  have hrho : ∀ x z, Measurable fun q => (d q).rho x z := fun x z => by
    have e : ∀ q, (d q).rho x z = (torusDist x z : ℝ) * Real.sqrt (β / mm) := fun _ => rfl
    simp only [e]
    exact measurable_const
  have hJ : Measurable fun q => (d q).J 0 := by
    refine Measurable.iSup fun a => Finset.measurable_sum _ fun b _ => ?_
    exact ((hmass b).mul ((hrho a b).pow_const _)).mul ((hD a b).pow_const 2)
  have hP : ∀ x z, Measurable fun q => (d q).P x z := fun x z => (hmass z).mul (hD x z)
  change MeasurableSet {q | fourthTests_node p 𝔪 B4 (d q)}
  simp only [fourthTests_node, FourthLine, Set.ofPred_and]
  refine (measurableSet_le hJ measurable_const).inter (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ ?_))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => measurableSet_le
      (Finset.measurable_sum _ fun z _ => (hP x z).mul (hrho x z)) measurable_const
  · have eβ : ∀ q, (d q).β = β := fun _ => rfl
    simp only [eβ]
    refine measurableSet_le (Measurable.div_const (Finset.measurable_sum _ fun u _ =>
      Finset.measurable_sum _ fun v _ => Measurable.mul ?_ ((hC u v).norm.pow_const 2)) _)
      measurable_const
    exact (Real.measurable_exp.comp
      ((((hrho u v).div_const _).const_mul _).pow_const _)).pow_const _
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun l' => MeasurableSet.iInter fun _ => MeasurableSet.iInter
      fun _ => MeasurableSet.iInter fun x => measurableSet_le
      (Finset.measurable_sum _ fun z _ => ?_) measurable_const
    exact ((hmass z).mul (((hrho x z).const_mul _).pow_const _)).mul ((hD x z).pow_const 2)

/-! ### The stop and the tests -/

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] {κt : Type}

/-- The node condition of the stop of §14.8 at the node `i`: the root exists, the scalar part of
(14.2) [wa:ordinary] holds with `B = 𝔪_c𝔟^{−d/12}`, and `fourthTests_node` holds at the level
`B₄(s_i)` of (14.12) [wa:decline]. -/
def fourthTests_stop (p : FourthTests_Cst) (E 𝔪 𝔟 ρ CP C Δ Cp j₀ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κt) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  (stageRoot E 𝔪 𝔟 ρ m g c k ω i).isSome ∧
    passDiagData_OK d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
      (1 / (1 / 𝔪 * m.im) * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp (stageData E 𝔪 𝔟 ρ m g c k ω i) ∧
    fourthTests_node p 𝔪 (rowB4 𝔪 j₀ (gridTime g i)) (stageData E 𝔪 𝔟 ρ m g c k ω i)

/-- The stage tests of §14.8 of Proposition 8 [wa:prop] for the corrections `ℰ`: the draws, the
primitives and the second-order sums of the observables, stopped at the first node where
`fourthTests_stop` fails, with the tolerances `𝔟^{−d/200}` and `(l²)^{−4}`. -/
def fourthTests_T (p : FourthTests_Cst) (E 𝔪 𝔟 ρ CP C Δ Cp j₀ : ℝ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k
    (fourthTests_stop p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g (oneCell ℰ) k)
    (fourthTests_list l p (fourthTests_kappa 𝔪 m.im j₀))
    (fourthTests_list l p (fourthTests_kappa 𝔪 m.im j₀))
    (𝔟 ^ (-(dExp / 200))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}

/-- The tests of §14.8 are causal: the tests of stage `j` read the corrections at joins `≤ j`
only. -/
theorem fourthTests_causal (p : FourthTests_Cst) (E 𝔪 𝔟 ρ CP C Δ Cp j₀ : ℝ) (m : ℂ)
    (g : GridNodes n) (k : ℕ → ℕ) (hk : StrictMono k) :
    TestCausalE (fourthTests_T (l := l) (Ωs := Ωs) p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g k) := by
  intro ℰ ℰ' j ω h
  have hcell : (oneCell (l := l) ℰ).cell = (oneCell ℰ').cell := rfl
  have h' : ∀ j' ≤ j, (oneCell ℰ).V j' ω = (oneCell ℰ').V j' ω ∧
      (oneCell ℰ).Φ j' ω = (oneCell ℰ').Φ j' ω := fun j' hj' =>
    ⟨rfl, funext fun _ => h j' hj'⟩
  obtain ⟨-, hN⟩ := stepTestProb_node_causal E 𝔪 𝔟 ρ m g _ _ hcell k hk ω j h'
  refine stepTestProb_stageTestOK_congr E 𝔪 𝔟 ρ m g _ _ k hk _ _ _ _ _ _ ω j (fun r hr => ?_)
    fun i hi hi' X => (stepTestProb_local_causal E 𝔪 𝔟 ρ m g _ _ hcell k hk ω j h' i hi hi').2 X
  obtain ⟨hR, hD⟩ := hN (k j + r) (by omega) (by omega)
  simp only [fourthTests_stop, hR, hD]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass scale and the width of the state at a node do not depend on the sample. -/
private theorem fourthTests_data_const (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κt) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageData E 𝔪 𝔟 ρ m g c k ω i =
      ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
        (stageData E 𝔪 𝔟 ρ m g c k ω i).G, (stageData E 𝔪 𝔟 ρ m g c k ω i).ν⟩ := by
  by_cases hi : i < k 0
  · simp only [stageData, hi, ↓reduceIte]
    rfl
  · simp only [stageData, hi, ↓reduceIte]
    rfl

/-- The stop of §14.8 is measurable for the past at the node. -/
theorem fourthTests_stop_measurable (p : FourthTests_Cst) (E 𝔪 𝔟 ρ CP C Δ Cp j₀ : ℝ) (m : ℂ)
    (g : GridNodes n) (c : StageCorr l (GridSpace (Site l) n Ωs) κt) (k : ℕ → ℕ)
    (hk : Monotone k) (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (i : ℕ) :
    MeasurableSet[gridPast i]
      {ω | fourthTests_stop p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g c k ω i} := by
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV i
  let d₀ := clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  have hO := passDiagData_OK_measurableSet (l := l) (1 / (1 / 𝔪 * m.im))
    (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i)) d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
    (1 / (1 / 𝔪 * m.im) * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp
  have hN := fourthTests_meas_node (l := l) p 𝔪 (rowB4 𝔪 j₀ (gridTime g i))
    (1 / (1 / 𝔪 * m.im)) (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i))
  have e : {ω : GridSpace (Site l) n Ωs | fourthTests_stop p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g c k ω i} =
      {ω | (stageRoot E 𝔪 𝔟 ρ m g c k ω i).isSome = true} ∩
        (fun ω => ((stageData E 𝔪 𝔟 ρ m g c k ω i).G, (stageData E 𝔪 𝔟 ρ m g c k ω i).ν)) ⁻¹'
          ({q : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) |
              passDiagData_OK d₀ (d₀.β / d₀.m) (gridTime g i) m 𝔟 (Real.log 𝔪)
                (1 / (1 / 𝔪 * m.im) * 𝔟 ^ (-(dExp / 12))) CP C Δ Cp
                ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i), q.1, q.2⟩} ∩
            {q | fourthTests_node p 𝔪 (rowB4 𝔪 j₀ (gridTime g i))
              ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i), q.1, q.2⟩}) := by
    ext ω
    have hc := fourthTests_data_const E 𝔪 𝔟 ρ m g c k ω i
    simp only [fourthTests_stop, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, d₀]
    rw [← hc]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) (hO.inter hN))

/-- The states of a stage under the stop (§14.8): for large `𝔪`, at a node `k_j ≤ i < k_{j+1}`
where the stop condition of a symmetric `ℰ` holds, the root `ν_i` satisfies the hypotheses of the
one-step expansion at the state `(Z_i, s_i)` of the base of stage `j`, the state at `i` is the base
data of `ν_i`, and `fourthTests_node` holds there. -/
theorem fourthTests_stageNode (p : FourthTests_Cst) (c₀ C₀ Ab B₀ : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) : ∀ᶠ 𝔪 : ℝ in atTop,
    ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E aρ CP C Δ Cp j₀ : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → 19 ≤ aρ → Δ ≤ 1 / 4 → 1 ≤ Cp →
    ∀ (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → 0 ≤ gridTime g i →
      gridTime g i ≤ 60 * Real.log 𝔪 →
      fourthTests_stop p E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp j₀ m g (oneCell ℰ) k ω i →
      ∃ ν₀ : Site l → ℂ,
        stageRoot E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (oneCell ℰ) k ω i = some ν₀ ∧
        PassDiagNode_Pt (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im (((l : ℝ) ^ 2) ^ (-aρ))
          ((l : ℝ) ^ 2) 𝔟 (Ab * (2 * B₀ + 64)) (2 * Cp) (𝔟 ^ (-(dExp / 12)))
          (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ ∧
        stageData E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (oneCell ℰ) k ω i =
          baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
            (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ ∧
        fourthTests_node p 𝔪 (rowB4 𝔪 j₀ (gridTime g i))
          (stageData E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (oneCell ℰ) k ω i) := by
  filter_upwards [passDiagTests_stageNode c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀] with 𝔪 hnode
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs _ g E aρ CP C Δ Cp j₀ ℰ k hk hs haρ hΔ
    hCp ω j i hji hij hs0 hs1 hstop
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by
    rw [stageRoot_eq_E, hcorr]
  have hD := stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i
  obtain ⟨hsome, hOK, hN⟩ := hstop
  have hpass : passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω i := by
    refine ⟨by rw [← hR]; exact hsome, ?_⟩
    rw [hD]
    exact hOK
  obtain ⟨ν₀, hν, hP, hdat⟩ := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E aρ CP C Δ
    Cp ℰ k hk hs haρ hΔ hCp ω j i hji hij hs0 hs1 hpass
  exact ⟨ν₀, hR.trans hν, hP, hD.symm.trans hdat, hN⟩

end Process

/-! ### The column terms of the drift at the orders of the tests -/

/-- With `b = (δ_lρ_a·)^l`, `l ≥ 1`: `𝓘 ≤ (3 + √J)B` when `∫D_x² dc ≤ J`, `∫D_xyρ_xy dc ≤
max(1, K₀)` and `∫b⁴D_x² dc ≤ B` with `B ≥ 1`, by the injection estimate of §14.8. -/
private theorem fourthTests_colI (d : RespData l) (hd : RootState d) {Bs K₀ J B : ℝ} (hBs : 0 ≤ Bs)
    {n : ℕ} (hn : 1 ≤ n) (hM : ∀ x, ∑ y, d.P x y * d.rho x y ≤ max 1 K₀)
    (hJ : ∀ x, ∑ y, d.mass y * d.D x y ^ 2 ≤ J) (hB1 : 1 ≤ B)
    (hB : ∀ x, ∑ y, d.mass y * (fourth_delta Bs K₀ n * d.rho x y) ^ (4 * n) * d.D x y ^ 2 ≤ B)
    (a : Site l) :
    colI d 2 (fun y => (fourth_delta Bs K₀ n * d.rho a y) ^ n) a ≤ (3 + Real.sqrt J) * B := by
  obtain ⟨-, hc, hDs, hrow⟩ := fourthTests_root d hd
  have hmass : ∀ x, 0 ≤ d.mass x := fun x => (hc x).le
  have hm : 0 ≤ d.m := hd.2.1.le
  have hD0 : ∀ x y, 0 ≤ d.D x y := fun x y =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm (hmass x)) (hmass y))
  have hDs' : ∀ x y, d.D x y = d.D y x := fun x y => (hDs x y).symm
  have hM' : ∀ x, ∑ y, d.mass y * d.D x y * d.rho x y ≤ max 1 K₀ := hM
  have h := fourth_inject (c := d.mass) (D := d.D) (ρ := d.rho) (δ := fourth_delta Bs K₀ n)
    (J := J) (M := max 1 K₀) hn (fourth_delta_pos hBs K₀ n).le hmass hD0 hDs' hrow
    (fourth_rho_nonneg d) (fourth_rho_comm d) (fourth_rho_triangle d) hB hJ hM' a
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hsB : 1 ≤ Real.sqrt B := Real.one_le_sqrt.2 hB1
  have hsJ := Real.sqrt_nonneg J
  have h2 : 2 * (4 ^ n * fourth_delta Bs K₀ n) * max 1 K₀ ≤ 1 / 6 := by
    have h1 : 0 < max 1 K₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h3 : 0 < Bs + 3 := by linarith
    rw [fourth_delta_mul]
    have e : 2 * (4 * (max 1 K₀ * (Bs + 3)))⁻¹ * max 1 K₀ = 1 / (2 * (Bs + 3)) := by
      field_simp
      ring
    rw [e]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsum : 2 * Real.sqrt B + 2 * (4 ^ n * fourth_delta Bs K₀ n) * max 1 K₀ *
      (Real.sqrt J + Real.sqrt B) ≤ (3 + Real.sqrt J) * Real.sqrt B := by
    have h4 := mul_le_mul_of_nonneg_right h2 (add_nonneg hsJ (Real.sqrt_nonneg B))
    have h5 := le_mul_of_one_le_right hsJ hsB
    nlinarith
  have hinj : ∑ x, d.mass x * ((fourth_delta Bs K₀ n * d.rho a x) ^ (2 * n) *
      ∑ y, d.mass y * d.D x y * d.D a y) ^ 2 ≤ ((3 + Real.sqrt J) * Real.sqrt B) ^ 2 := by
    refine h.trans (pow_le_pow_left₀ (add_nonneg (by positivity) (mul_nonneg (mul_nonneg
      (mul_nonneg zero_le_two (mul_nonneg (pow_nonneg (by norm_num) _)
      (fourth_delta_pos hBs K₀ n).le)) (le_trans zero_le_one (le_max_left _ _)))
      (add_nonneg hsJ (Real.sqrt_nonneg B)))) hsum 2)
  obtain ⟨f, hf⟩ : ∃ f : Site l → ℝ, f = fun x =>
    (fourth_delta Bs K₀ n * d.rho a x) ^ (2 * n) * d.D a x := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℝ, g = fun x =>
    (fourth_delta Bs K₀ n * d.rho a x) ^ (2 * n) * ∑ y, d.mass y * d.D x y * d.D a y :=
    ⟨_, rfl⟩
  have hf2 : ∑ x, d.mass x * f x ^ 2 ≤ B := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hB a)
    rw [hf, show 4 * n = 2 * n * 2 by ring, pow_mul (fourth_delta Bs K₀ n * d.rho a x) (2 * n) 2]
    ring
  have hg2 : ∑ x, d.mass x * g x ^ 2 ≤ ((3 + Real.sqrt J) * Real.sqrt B) ^ 2 := by
    rw [hg]
    exact hinj
  have e : colI d 2 (fun y => (fourth_delta Bs K₀ n * d.rho a y) ^ n) a =
      ∑ x, d.mass x * (f x * g x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : ∑ y, d.P x y * d.D y a = ∑ y, d.mass y * d.D x y * d.D a y :=
      Finset.sum_congr rfl fun y _ => by
        rw [hDs' y a]
        rfl
    rw [e1, hDs' x a, show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← pow_mul, hf, hg,
      show n * (2 * 2) = 2 * n + 2 * n by ring, pow_add]
    ring
  rw [e]
  have hcs : (∑ x, d.mass x * (f x * g x)) ^ 2 ≤
      (∑ x, d.mass x * f x ^ 2) * ∑ x, d.mass x * g x ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hmass x) (sq_nonneg _))
      (fun x _ => mul_nonneg (hmass x) (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
  have hR : 0 ≤ (3 + Real.sqrt J) * B := mul_nonneg (by linarith) hB0
  refine le_of_pow_le_pow_left₀ two_ne_zero hR (hcs.trans ?_)
  refine (mul_le_mul hf2 hg2 (Finset.sum_nonneg fun x _ => mul_nonneg (hmass x) (sq_nonneg _))
    hB0).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt hB0]
  ring

/-- With `b ≡ 1`: `𝓘 ≤ J` when `∫D_x² dc ≤ J`. -/
private theorem fourthTests_colI_zero (d : RespData l) (hd : RootState d) {J : ℝ}
    (hJ : ∀ x, ∑ y, d.mass y * d.D x y ^ 2 ≤ J) (a : Site l) :
    colI d 2 (fun _ => 1) a ≤ J := by
  obtain ⟨-, hc, hDs, hrow⟩ := fourthTests_root d hd
  have hmass : ∀ x, 0 ≤ d.mass x := fun x => (hc x).le
  have hm : 0 ≤ d.m := hd.2.1.le
  have hD0 : ∀ x y, 0 ≤ d.D x y := fun x y =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm (hmass x)) (hmass y))
  have hDs' : ∀ x y, d.D x y = d.D y x := fun x y => (hDs x y).symm
  have hJ0 : 0 ≤ J := (Finset.sum_nonneg fun y _ => mul_nonneg (hmass y) (sq_nonneg _)).trans (hJ a)
  set g : Site l → ℝ := fun x => ∑ y, d.mass y * d.D x y * d.D a y with hg
  have e : colI d 2 (fun _ => 1) a = ∑ x, d.mass x * (d.D a x * g x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : ∑ y, d.P x y * d.D y a = g x :=
      Finset.sum_congr rfl fun y _ => by
        rw [hDs' y a]
        rfl
    rw [e1, hDs' x a, show (2 : ℕ) - 1 = 1 from rfl, pow_one, one_pow]
    ring
  have hg2 : ∑ x, d.mass x * g x ^ 2 ≤ J := by
    have h1 : ∀ x, g x ^ 2 ≤ ∑ y, (d.mass y * d.D x y) * d.D a y ^ 2 := by
      intro x
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (f := fun y => d.mass y * d.D x y) (g := fun y => (d.mass y * d.D x y) * d.D a y ^ 2)
        (r := fun y => d.mass y * d.D x y * d.D a y)
        (fun y _ => mul_nonneg (hmass y) (hD0 x y))
        (fun y _ => mul_nonneg (mul_nonneg (hmass y) (hD0 x y)) (sq_nonneg _))
        (fun y _ => le_of_eq (by ring)) |>.trans (le_of_eq ?_)
      rw [hrow x, one_mul]
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hmass x)).trans ?_
    have h2 : ∑ x, d.mass x * ∑ y, (d.mass y * d.D x y) * d.D a y ^ 2 =
        ∑ y, d.mass y * d.D a y ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h3 : ∀ x, d.mass x * (d.mass y * d.D x y * d.D a y ^ 2) =
          (d.mass y * d.D a y ^ 2) * (d.mass x * d.D y x) := fun x => by
        rw [hDs' x y]
        ring
      simp_rw [h3]
      rw [← Finset.mul_sum, hrow y, mul_one]
    rw [h2]
    exact hJ a
  rw [e]
  have hcs : (∑ x, d.mass x * (d.D a x * g x)) ^ 2 ≤
      (∑ x, d.mass x * d.D a x ^ 2) * ∑ x, d.mass x * g x ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (hmass x) (sq_nonneg _))
      (fun x _ => mul_nonneg (hmass x) (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
  refine le_of_pow_le_pow_left₀ two_ne_zero hJ0 (hcs.trans ?_)
  rw [sq]
  exact mul_le_mul (hJ a) hg2 (Finset.sum_nonneg fun x _ => mul_nonneg (hmass x) (sq_nonneg _))
    hJ0

/-! ### The rates -/

/-- The primitives: with the bracket `𝔪^{−1/24}` per unit time over a stage of length at most
`2L₀` and the threshold `𝔟^{−d/200}`, their failure is at most `𝔪^{−D_*}/192`. -/
private theorem fourthTests_prim (DS B₀ L₀ : ℝ) (hDS : 0 ≤ DS) (hB₀ : 0 ≤ B₀) (hL₀ : 0 < L₀) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ 𝔟 V num : ℝ, 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 0 ≤ V → V ≤ 𝔪 ^ (2 * B₀ + 2) →
      0 ≤ num → num ≤ 𝔪 →
      num * (2 * V * Real.exp (-(𝔟 ^ (-(dExp / 200))) ^ 2 /
        (8 * (𝔪 ^ (-(1 / 24 : ℝ)) * (2 * L₀))))) ≤ 𝔪 ^ (-DS) / 192 := by
  have hd : dExp / 50 ≤ 1 / 48 := by norm_num [dExp]
  have hd0 : 0 < dExp := by norm_num [dExp]
  obtain ⟨M, -, hM⟩ := stb_log_large (K0 := Real.log 384) (K1 := DS + 2 * B₀ + 3)
    (K2 := 16 * L₀) (e := 1 / 48) (Real.log_nonneg (by norm_num)) (by linarith) (by positivity)
    (by norm_num)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (2 : ℝ)] with 𝔪 h𝔪M h𝔪2
  intro 𝔟 V num h𝔟 h𝔟2 hV0 hV hnum0 hnum
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  set θ := 𝔪 ^ (-(1 / 24 : ℝ)) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos h𝔪0 _
  have htol : (𝔟 ^ (-(dExp / 200))) ^ 2 = 𝔟 ^ (-(dExp / 100)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
    congr 1
    push_cast
    ring
  have h𝔟sq : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    exact h𝔟2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h𝔪2) h𝔪0.le)
  have hlow : 𝔪 ^ (-(dExp / 50)) ≤ 𝔟 ^ (-(dExp / 100)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos h𝔟 h𝔟sq (show -(dExp / 100) ≤ 0 by linarith)
    rwa [← Real.rpow_mul h𝔪0.le, show (2 : ℝ) * -(dExp / 100) = -(dExp / 50) by ring] at h1
  have hX : 𝔪 ^ (1 / 48 : ℝ) / (16 * L₀) ≤
      (𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (θ * (2 * L₀))) := by
    have hden0 : 0 < 8 * (θ * (2 * L₀)) := by positivity
    rw [htol, div_le_div_iff₀ (by positivity) hden0]
    have e1 : 𝔪 ^ (1 / 48 : ℝ) * θ ≤ 𝔪 ^ (-(dExp / 50)) := by
      rw [hθ, ← Real.rpow_add h𝔪0]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
    calc 𝔪 ^ (1 / 48 : ℝ) * (8 * (θ * (2 * L₀)))
        = (𝔪 ^ (1 / 48 : ℝ) * θ) * (16 * L₀) := by ring
      _ ≤ 𝔟 ^ (-(dExp / 100)) * (16 * L₀) :=
          mul_le_mul_of_nonneg_right (e1.trans hlow) (by positivity)
  have hbig : Real.log 384 + (DS + 2 * B₀ + 3) * Real.log 𝔪 ≤
      (𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (θ * (2 * L₀))) := (hM 𝔪 h𝔪M).trans hX
  have hexp : Real.exp (-(𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (θ * (2 * L₀)))) ≤
      𝔪 ^ (-(DS + 2 * B₀ + 3)) / 384 := by
    rw [neg_div]
    refine (Real.exp_le_exp.2 (neg_le_neg hbig)).trans (le_of_eq ?_)
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 384),
      Real.rpow_def_of_pos h𝔪0, show Real.log 𝔪 * -(DS + 2 * B₀ + 3) =
        -((DS + 2 * B₀ + 3) * Real.log 𝔪) by ring]
    ring
  have h1 : num * (2 * V) ≤ 2 * 𝔪 ^ (2 * B₀ + 3) := by
    have h2 : num * V ≤ 𝔪 * 𝔪 ^ (2 * B₀ + 2) := mul_le_mul hnum hV hV0 h𝔪0.le
    have h3 : 𝔪 * 𝔪 ^ (2 * B₀ + 2) = 𝔪 ^ (2 * B₀ + 3) := by
      rw [show 2 * B₀ + 3 = (2 * B₀ + 2) + 1 by ring, Real.rpow_add_one h𝔪0.ne', mul_comm]
    linarith
  have h4 : 𝔪 ^ (2 * B₀ + 3) * 𝔪 ^ (-(DS + 2 * B₀ + 3)) = 𝔪 ^ (-DS) := by
    rw [← Real.rpow_add h𝔪0]
    congr 1
    ring
  calc num * (2 * V * Real.exp (-(𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (θ * (2 * L₀)))))
      = num * (2 * V) *
          Real.exp (-(𝔟 ^ (-(dExp / 200))) ^ 2 / (8 * (θ * (2 * L₀)))) := by ring
    _ ≤ 2 * 𝔪 ^ (2 * B₀ + 3) * (𝔪 ^ (-(DS + 2 * B₀ + 3)) / 384) :=
        mul_le_mul h1 hexp (Real.exp_pos _).le
          (mul_nonneg (by norm_num) (Real.rpow_nonneg h𝔪0.le _))
    _ = 𝔪 ^ (2 * B₀ + 3) * 𝔪 ^ (-(DS + 2 * B₀ + 3)) / 192 := by ring
    _ = 𝔪 ^ (-DS) / 192 := by rw [h4]

/-- The second-order sums: with the squared Hessian cap `c V^E` and a mesh `V^{−A_g}`,
`A_g ≥ E + 14 + D_*`, their failure is at most `𝔪^{−D_*}/192`. -/
private theorem fourthTests_chaos (DS Ec c : ℝ) (hDS : 0 ≤ DS) (hc : 0 < c) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ V mesh Ag num K : ℝ, 𝔪 ^ 64 ≤ V → 0 ≤ mesh → mesh ≤ V ^ (-Ag) →
      Ec + 14 + DS ≤ Ag → 0 ≤ num → num ≤ V → K ^ 2 ≤ c * V ^ Ec →
      num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * K ^ 2) /
        (V ^ (-(4 : ℝ))) ^ 2)) ≤ 𝔪 ^ (-DS) / 192 := by
  filter_upwards [eventually_ge_atTop (192 * 8 * c), eventually_ge_atTop (1 : ℝ)] with 𝔪 hK h1
  intro V mesh Ag num K hV hmesh0 hmesh hAg hnum0 hnum hKc
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h1 (by norm_num)
  have h𝔪V : 𝔪 ≤ V := h𝔪64.trans hV
  have hV1 : 1 ≤ V := h1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  have e1 : (V ^ (-(4 : ℝ))) ^ 2 = (V ^ (8 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast (V ^ (-(4 : ℝ))), ← Real.rpow_mul hV0.le,
      ← Real.rpow_natCast V 8, ← Real.rpow_neg hV0.le]
    norm_num
  set X := V ^ Ec with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hV0 _
  have hbig : V ^ (13 : ℕ) * X * mesh ≤ V ^ (-(1 : ℝ) - DS) := by
    have h2 : V ^ (13 : ℕ) * X * V ^ (-Ag) ≤ V ^ (-(1 : ℝ) - DS) := by
      rw [hX, ← Real.rpow_natCast V 13, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      push_cast
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hmesh
      (mul_nonneg (pow_nonneg hV0.le _) hX0.le)) h2
  have hVDS : V ^ (-(1 : ℝ) - DS) ≤ 𝔪 ^ (-DS) * V⁻¹ := by
    rw [show -(1 : ℝ) - DS = -DS + -1 by ring, Real.rpow_add hV0, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪V (by linarith)) (inv_nonneg.2 hV0.le)
  have hsum : num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * K ^ 2) /
      (V ^ (-(4 : ℝ))) ^ 2)) ≤ 8 * c * (1 / 𝔪 ^ 2) * (V ^ (13 : ℕ) * X * mesh) := by
    rw [e1, div_inv_eq_mul]
    have h0 : num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * K ^ 2) * V ^ (8 : ℕ))) ≤
        num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * (c * X)) * V ^ (8 : ℕ))) := by
      have hpre : 0 ≤ 1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 := by
        have := one_div_pos.2 h𝔪0
        positivity
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKc hpre) (by norm_num))
        (pow_nonneg hV0.le _)) (sq_nonneg _)) hnum0
    refine h0.trans ?_
    have h3 : num * (V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * (c * X)) * V ^ (8 : ℕ))) =
        num * (8 * c * (1 / 𝔪 ^ 2) * (V ^ (12 : ℕ) * X * mesh)) := by
      ring
    rw [h3]
    have h4 : 0 ≤ 8 * c * (1 / 𝔪 ^ 2) * (V ^ (12 : ℕ) * X * mesh) := by
      have := hX0.le
      positivity
    refine (mul_le_mul_of_nonneg_right hnum h4).trans (le_of_eq ?_)
    ring
  refine hsum.trans ?_
  have h4 : 8 * c * (1 / 𝔪 ^ 2) * (V ^ (13 : ℕ) * X * mesh) ≤
      8 * c * (1 / 𝔪 ^ 2) * (𝔪 ^ (-DS) * V⁻¹) :=
    mul_le_mul_of_nonneg_left (hbig.trans hVDS) (by positivity)
  refine h4.trans ?_
  have h5 : 8 * c * (1 / 𝔪 ^ 2) * V⁻¹ ≤ 1 / 192 := by
    have h6 : 192 * 8 * c ≤ V := hK.trans h𝔪V
    have h7 : (1 : ℝ) / 𝔪 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ h1
    have h8 : 8 * c * V⁻¹ ≤ 1 / 192 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hV0 (by norm_num)]
      linarith
    calc 8 * c * (1 / 𝔪 ^ 2) * V⁻¹ = 8 * c * V⁻¹ * (1 / 𝔪 ^ 2) := by ring
      _ ≤ 8 * c * V⁻¹ * 1 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 1 / 192 := by rwa [mul_one]
  have h9 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  calc 8 * c * (1 / 𝔪 ^ 2) * (𝔪 ^ (-DS) * V⁻¹)
      = 𝔪 ^ (-DS) * (8 * c * (1 / 𝔪 ^ 2) * V⁻¹) := by ring
    _ ≤ 𝔪 ^ (-DS) * (1 / 192) := mul_le_mul_of_nonneg_left h5 h9
    _ = 𝔪 ^ (-DS) / 192 := by ring

/-! ### The branch of a node -/

/-- The continuation branch of a node under the stop: the primitive caps on the step ball and the
branch state of the one-step expansion. -/
private theorem fourthTests_branch {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A) {H0 : Matrix (Site l) (Site l) ℂ}
    {E γ Y ρ V M a P η : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : PassDiagNode_Pt H0 E γ Y ρ V M a P η p ν₀) :
    BaseExpand_Prim H0 E γ (stepTestBound_nu H0 E γ ρ ν₀) (stepTestBound_U V ρ p) V
        ((Cd + 16) * V ^ (A + 2)) ∧
      BranchState' H0 E γ Y a (4 / 3) M (stepTestBound_nu H0 E γ ρ ν₀) (stepTestBound_U V ρ p) p ∧
      baseBranch H0 E γ Y (stepTestBound_nu H0 E γ ρ ν₀) p = baseData H0 E γ Y p ν₀ := by
  obtain ⟨hbranch, hpU, hνp, hstep, -, hder⟩ := hbr l H0 E γ V ρ p ν₀ h.realSym h.γ_pos h.side_le
    h.beta_le h.root h.inv h.cap h.ρ_pos h.ρ_le
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans h.side_le
  have hV0 : 0 < V := by linarith
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hV18' : 0 ≤ V ^ (-18 : ℝ) := Real.rpow_nonneg hV0.le _
  have hρ1 : ρ ≤ 1 / 1000 := by
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := h.ρ_le
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hball : 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
    calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
          have := h.ρ_pos.le
          gcongr
          linarith
      _ ≤ 1 / 2 := by norm_num
  have hρV : ρ ≤ V⁻¹ := by
    have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := h.ρ_le
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1
  have hds : ∀ q ∈ stepTestBound_U V ρ p, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    have h4 := norm_nonneg (q.1 - p.1)
    linarith
  have hprim := (be_prim h.realSym h.γ_pos h.side_le h.beta_le h.root h.cap hρV hCd hA hbranch hds
    (fun q hq => (hstep q hq).2) hder).1
  have ed : baseBranch H0 E γ Y (stepTestBound_nu H0 E γ ρ ν₀) p = baseData H0 E γ Y p ν₀ := by
    change baseData H0 E γ Y p (stepTestBound_nu H0 E γ ρ ν₀ p) = _
    rw [show stepTestBound_nu H0 E γ ρ ν₀ p = ν₀ from hνp]
  have hmass := passDiagNode_mass_pos h.γ_pos h.Y_pos (Y := Y) h.root
  obtain ⟨-, -, eQ, -⟩ := passDiagCaps_base_eq H0 E γ h.Y_pos p ν₀
  have hinv : InvBound (baseData H0 E γ Y p ν₀) (4 / 3) := by
    have h1 := (invBound_iff_opNormLe (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3)
      (div_pos (mul_pos h.γ_pos (Real.exp_pos _)) (one_div_pos.2 h.γ_pos))
      (fun z => h.root.2.2 z)).1 h.inv
    refine (invBound_iff_opNormLe _ (4 / 3) (hmass (0, 0)).1 fun z => (hmass z).2.1).2 ?_
    rw [show analyticQ (baseData H0 E γ Y p ν₀).G (baseData H0 E γ Y p ν₀).β = _ from eQ]
    exact h1
  exact ⟨hprim, ⟨h.realSym, h.γ_pos, h.Y_pos, h.one_lt, hbranch, hpU, by rw [ed]; exact hinv,
    by rw [ed]; exact h.size⟩, ed⟩

/-! ### The failure probability -/

/-- The stage tests of §14.8 of Proposition 8 [wa:prop]: causal in the corrections, measurable for
the past at the end of the stage, and failing with conditional probability at most `𝔪^{−D_*}/64`
given the past at its start. -/
theorem fourthTests_prob (p : FourthTests_Cst) (hp : p.OK) (c₀ C₀ Ab B₀ L₀ : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hL₀ : 0 < L₀) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (E aρ CP C Δ Cp Cc Ag j₀ : ℝ) (N : ℕ) (k : ℕ → ℕ),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k → 19 ≤ aρ → Δ ≤ 1 / 4 → 1 ≤ Cp →
      StepTestsE (l := l) 𝔪 p.DS P k N
        (CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k N 2 Cc)
        (fourthTests_T (l := l) (Ωs := Ωs) p E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp j₀ m g k) := by
  obtain ⟨hBs, hJ, hDS, hδR, hζm, hbS, hbS1⟩ := id hp
  obtain ⟨Cd, A, hCd, hA, hbranch⟩ := stb_branch_ex
  set a := Ab * (2 * B₀ + 64) with ha_def
  have ha : 0 < a := mul_pos (by linarith) (by linarith)
  obtain ⟨Cst, hCst, hdrift⟩ :=
    fourthStep_drift (4 / 3) a (4 + Real.sqrt p.J + 2 * p.J) (by norm_num) ha
  have herr := fourthTests_err (4 / 3) a Ab p.J p.δR p.ζm p.bS p.DS p.lmax
    (fourthTests_delta p.Bs p.K₀) (by norm_num) ha (lt_of_lt_of_le one_pos hAb) hJ hδR hζm hbS
    hbS1 hDS (fun n => (fourthTests_delta_mem hBs p.K₀ n).1.le)
  set cK : ℝ := (8 ^ (2 * p.lmax + 6) * 576 ^ 2 * 2048 * (Cd + 16) ^ (14 * p.lmax + 18)) ^ 2
    with hcK
  set Ec : ℝ := (A + 2) * (28 * p.lmax + 36) with hEc
  have hcK0 : 0 < cK := by
    have : 0 < Cd + 16 := by linarith
    positivity
  have hEc0 : 0 ≤ Ec := mul_nonneg (by linarith) (by positivity)
  have hev : ∀ (K s : ℝ), 0 < s → ∀ᶠ 𝔪 : ℝ in atTop, K ≤ 𝔪 ^ s := fun K s hs =>
    (tendsto_rpow_atTop hs).eventually_ge_atTop K
  refine ⟨Ec + 14 + p.DS, ?_⟩
  filter_upwards [fourthTests_stageNode p c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, herr,
    fourthTests_prim p.DS B₀ L₀ hDS hB₀ hL₀, fourthTests_chaos p.DS Ec cK hDS hcK0,
    eventually_ge_atTop (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ)), eventually_ge_atTop (16 : ℝ),
    eventually_ge_atTop (1 / c₀), hev (22 * C₀) (1 / 20) (by norm_num),
    hev p.J (1 / 10) (by norm_num), hev (4 * (1 + p.J) + Cst) (1 / 16) (by norm_num),
    eventually_ge_atTop ((p.lmax : ℝ) + 1)]
    with 𝔪 hnode herr hprim hchaos hC12 h16 hc₀𝔪 h22 hJ10 h416 hlm
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs _ P _ g E aρ CP C Δ Cp Cc Ag j₀ N k hAg
    hmesh hdiv haρ hΔ hCp
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hk : StrictMono k := hdiv.1
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  have hl2 : 𝔪 ^ 64 ≤ V := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV1 : (1 : ℝ) ≤ V := h𝔪1.trans h𝔪V
  have hV0 : (0 : ℝ) < V := lt_of_lt_of_le one_pos hV1
  have hY10 : m.im ≤ 𝔪 ^ (1 / 10 : ℝ) := by
    have h20 : 1 ≤ 𝔪 ^ (1 / 20 : ℝ) := Real.one_le_rpow h𝔪1 (by norm_num)
    have hlog : Real.log 𝔪 ≤ 20 * 𝔪 ^ (1 / 20 : ℝ) := by
      have h := Real.log_le_rpow_div h𝔪0.le (show (0 : ℝ) < 1 / 20 by norm_num)
      have e : 𝔪 ^ (1 / 20 : ℝ) / (1 / 20) = 20 * 𝔪 ^ (1 / 20 : ℝ) := by ring
      linarith
    have h1 : m.im ≤ 22 * C₀ * 𝔪 ^ (1 / 20 : ℝ) := by
      refine hYhi.trans ?_
      have h2 : 2 + Real.log 𝔪 ≤ 22 * 𝔪 ^ (1 / 20 : ℝ) := by linarith
      calc C₀ * (2 + Real.log 𝔪) ≤ C₀ * (22 * 𝔪 ^ (1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hC₀.le
        _ = 22 * C₀ * 𝔪 ^ (1 / 20 : ℝ) := by ring
    refine h1.trans ((mul_le_mul_of_nonneg_right h22 (by positivity)).trans (le_of_eq ?_))
    rw [← Real.rpow_add h𝔪0]
    norm_num
  set κ := fourthTests_kappa 𝔪 m.im j₀ with hκ_def
  have hκ0 : 0 ≤ κ := by
    rw [hκ_def, fourthTests_kappa]
    have := Real.rpow_nonneg h𝔪0.le (0.01 : ℝ)
    positivity
  refine ⟨fourthTests_causal p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g k hk, fun ℰ hℰ => ?_⟩
  have hadapt : CorrAdapted k ℰ := hℰ.1
  have hs := hadapt.1
  have hme := hadapt.2
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV' : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  set OK := fourthTests_stop p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g (oneCell ℰ) k with hOKdef
  have hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    fourthTests_stop_measurable p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g (oneCell ℰ) k hk.monotone hΦ hV' i
  set obs := fourthTests_list l p κ with hobs_def
  have hobs := fourthTests_list_borel (l := l) p κ
  rw [← hobs_def] at hobs
  -- the observable at a node under the stop
  have hF : ∀ (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (ν₀ : Site l → ℂ),
      stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i = some ν₀ →
      ∀ (X : RespData l → Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ),
      stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => X d) i Z =
        X (baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im (Z, gridTime g i)
          (stepTestBound_nu (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ ν₀ (Z, gridTime g i))) := by
    intro ω j i ν₀ hν X Z
    rw [stageRoot_eq_E, hcorr] at hν
    rw [stageObsFn_eq_E, hcorr]
    change X (stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω j i Z) = _
    unfold stageLocalE stepTestBound_nu
    rw [hν]
    rfl
  -- the facts at the nodes before the stop
  have hpt : ∀ j < N, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → 0 ≤ gridTime g i ∧ ∃ ν₀ : Site l → ℂ,
        stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i = some ν₀ ∧
        PassDiagNode_Pt (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ V 𝔟 a (2 * Cp)
          (𝔟 ^ (-(dExp / 12))) (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ ∧
        fourthTests_node p 𝔪 (rowB4 𝔪 j₀ (gridTime g i))
          (baseData (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im
            (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀) := by
    intro j hj ω i hji hib
    have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
    have hτ := stepTestProb_stop_le (OK ω) k j
    have hij : i < k (j + 1) := by omega
    have hok : OK ω i := by
      have h := stepTestProb_stop_ok (OK ω) k j (r := i - k j) (by omega)
      rwa [show k j + (i - k j) = i by omega] at h
    obtain ⟨htimes, -⟩ := stb_stage (l := l) g hdiv hj h𝔟1.le h𝔪1 hl2
    obtain ⟨ht0, ht1, -⟩ := htimes i hji hij
    obtain ⟨ν₀, hν, hP, hdat, hN⟩ := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E aρ
      CP C Δ Cp j₀ ℰ k hk hs haρ hΔ hCp ω j i hji hij ht0 ht1 hok
    rw [hdat] at hN
    exact ⟨ht0, ν₀, hν, hP, hN⟩
  have hdiag : ∀ (δ : ℝ) (q : ℕ) (κ' : ℝ) (d : RespData l) (a b : Site l), a ≠ b →
      fourthStep_obs δ q κ' d a b = 0 := fun δ q κ' d a b hab => by
    simp only [fourthStep_obs, diagonal_apply_ne _ hab]
  -- smoothness of the observable at a node before the stop
  set K : ℝ := 8 ^ (2 * p.lmax + 6) * 576 ^ 2 * 2048 *
    ((Cd + 16) * V ^ (A + 2)) ^ (14 * p.lmax + 18) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ (Cd + 16) * V ^ (A + 2) := mul_nonneg (by linarith) (Real.rpow_nonneg hV0.le _)
    positivity
  have hsm : ∀ j < N, ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a' b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a' b)
        (gridX g (1 / 𝔪) i ω) ∧
      ∀ y y' : Site l,
        ‖iteratedFDeriv ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a' b)
          (gridX g (1 / 𝔪) i ω) ![Pi.single y 1, Pi.single y' 1]‖ ≤ K := by
    intro j hj X hX ω i hji hib a' b
    obtain ⟨-, ν₀, hν, hP, -⟩ := hpt j hj ω i hji hib
    obtain ⟨q, hq, rfl⟩ := fourthTests_list_mem hX
    have hqm : q ≤ p.lmax := by omega
    set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
    set δ' := fourthTests_delta p.Bs p.K₀ q with hδ'
    set κ' : ℝ := if q = 0 then 0 else κ with hκ'
    set pt : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hpt_def
    have hκ'0 : 0 ≤ κ' := by
      rw [hκ']
      split_ifs
      exacts [le_rfl, hκ0]
    have hfun : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => fourthStep_obs δ' q κ' d) i Z a' b) = fun Z =>
        fourthStep_obs δ' q κ' (baseData H0 E (1 / 𝔪) m.im (Z, pt.2)
          (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ (Z, pt.2))) a' b := by
      funext Z
      rw [hF ω j i ν₀ hν (fun d => fourthStep_obs δ' q κ' d) Z]
    by_cases hab : a' = b
    swap
    · have h0 : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
          (fun _ d => fourthStep_obs δ' q κ' d) i Z a' b) = fun _ => (0 : ℂ) := by
        rw [hfun]
        funext Z
        exact hdiag _ _ _ _ _ _ hab
      rw [h0]
      refine ⟨contDiffAt_const, fun y y' => ?_⟩
      rw [iteratedFDeriv_const_of_ne two_ne_zero]
      simpa using hK0
    subst hab
    obtain ⟨hBE, -, -⟩ := fourthTests_branch hCd hA hbranch hP
    set G : (Site l → ℝ) × ℝ → ℂ := fun q' => fourthStep_obs δ' q κ'
      (baseData H0 E (1 / 𝔪) m.im q' (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ q')) a' a' with hG
    have hδ'm := fourthTests_delta_mem hBs p.K₀ q
    have hcap : branchStep_cap (stepTestBound_U V ρ pt) G K := by
      refine fourthStep_cap (Y := m.im) hBE hγ hY ?_ ?_ ?_ ?_ hδ'm.1.le hδ'm.2 hκ'0 le_rfl hqm a'
      · rw [one_div]
        exact inv_anti₀ h𝔪0 h𝔪V
      · exact ((div_le_one h𝔪0).2 h𝔪1).trans hV1
      · refine le_trans ?_ hYlo
        refine inv_le_of_inv_le₀ hc₀ ?_
        rw [inv_eq_one_div]
        exact hc₀𝔪.trans h𝔪V
      · refine hY10.trans (le_trans ?_ h𝔪V)
        have h1 := Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (1 / 10 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at h1
    have hpU : pt ∈ stepTestBound_U V ρ pt := (fourthTests_branch (Y := m.im) hCd hA hbranch
      hP).2.1.2.2.2.2.2.1
    have hUo : IsOpen (stepTestBound_U V ρ pt) := hBE.isOpen
    have hGp : ContDiffAt ℝ 3 G pt := hcap.2.1.contDiffAt (hUo.mem_nhds hpU)
    refine ⟨?_, fun y y' => ?_⟩
    · rw [hfun]
      exact (hGp.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).comp pt.1
        (contDiffAt_id.prodMk contDiffAt_const)
    · rw [hfun]
      exact (stb_quad_le hUo hcap.2.1 hpU y y').trans (hcap.2.2 pt hpU 2 (by norm_num))
  have hd2 : ∀ j < N, ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a' b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a' b)
        (gridX g (1 / 𝔪) i ω) := fun j hj X hX ω i hji hib a' b =>
    (hsm j hj X hX ω i hji hib a' b).1
  have hd : ∀ j < N, ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a' b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a' b)
        (gridX g (1 / 𝔪) i ω) := fun j hj X hX ω i hji hib a' b =>
    (hd2 j hj X hX ω i hji hib a' b).differentiableAt (by norm_num)
  have hset : ∀ j, fourthTests_T (l := l) (Ωs := Ωs) p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g k ℰ j =
      {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k OK obs obs (𝔟 ^ (-(dExp / 200)))
        (V ^ (-(4 : ℝ))) ω j} := fun j => rfl
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hset j]
    exact stepTestProb_stageTestOK_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' OK _ _
      _ _ j (fun i hi => gridPast_mono (ι := Site l) (Ωs := Ωs) hi.le _ (hOK i)) hobs hobs
      (hd j hj) (hd2 j hj)
  -- the failure bound
  set θ : ℝ := 𝔪 ^ (-(1 / 24 : ℝ)) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos h𝔪0 _
  have hbr : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ q', ‖(stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) q'‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ q', ‖w q'‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ q', ‖((stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) q'‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ q', ‖w q'‖ ^ 2 := by
    intro X hX ω i hji hib w
    obtain ⟨ht0, ν₀, hν, hP, hNode⟩ := hpt j hj ω i hji hib
    obtain ⟨q, hq, rfl⟩ := fourthTests_list_mem hX
    have hqm : q ≤ p.lmax := by omega
    set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
    set δ' := fourthTests_delta p.Bs p.K₀ q with hδ'
    set κ' : ℝ := if q = 0 then 0 else κ with hκ'
    set pt : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hpt_def
    set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν_def
    set Xf : Site l → (Site l → ℝ) × ℝ → ℂ := fun x q' =>
      fourthStep_obs δ' q κ' (baseBranch H0 E (1 / 𝔪) m.im ν q') x x with hXf
    have hfun : ∀ a' b : Site l, (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => fourthStep_obs δ' q κ' d) i Z a' b) = fun Z =>
        fourthStep_obs δ' q κ' (baseData H0 E (1 / 𝔪) m.im (Z, pt.2) (ν (Z, pt.2))) a' b := by
      intro a' b
      funext Z
      rw [hF ω j i ν₀ hν (fun d => fourthStep_obs δ' q κ' d) Z]
    set D := fun y => stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
      (fun _ d => fourthStep_obs δ' q κ' d) i y with hD
    have hDoff : ∀ y a' b, a' ≠ b → D y a' b = 0 := by
      intro y a' b hab
      change fderiv ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => fourthStep_obs δ' q κ' d) i Z a' b) pt.1 (Pi.single y 1) = 0
      have h0 : (fun Z => fourthStep_obs δ' q κ'
          (baseData H0 E (1 / 𝔪) m.im (Z, pt.2) (ν (Z, pt.2))) a' b) = fun _ => (0 : ℂ) := by
        funext Z
        exact hdiag _ _ _ _ _ _ hab
      rw [hfun a' b, h0, fderiv_const_apply]
      rfl
    have hDdiag : ∀ y x, D y x x = fderiv ℝ (fun Z => Xf x (Z, pt.2)) pt.1 (Pi.single y 1) := by
      intro y x
      change fderiv ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => fourthStep_obs δ' q κ' d) i Z x x) pt.1 (Pi.single y 1) = _
      rw [hfun x x]
      rfl
    have hD_mulVec : ∀ y (z : Site l → ℂ) x, (D y *ᵥ z) x = D y x x * z x := by
      intro y z x
      rw [mulVec, dotProduct]
      exact Finset.sum_eq_single x (fun b _ hb => by rw [hDoff y x b hb.symm, zero_mul])
        fun h => absurd (Finset.mem_univ x) h
    have hD_conj : ∀ y (z : Site l → ℂ) x, ((D y)ᴴ *ᵥ z) x = star (D y x x) * z x := by
      intro y z x
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_single x (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ x) h
      rw [conjTranspose_apply, hDoff y b x hb, star_zero, zero_mul]
    -- the noise bound of the column moment at a site
    have hnoise : ∀ x, Real.sqrt (∑ y, ‖noiseCoef (1 / 𝔪) (Xf x) pt y‖ ^ 2) ≤
        𝔪 ^ (-(1 / 48 : ℝ)) := by
      intro x
      obtain ⟨-, hBS, ed⟩ := fourthTests_branch (Y := m.im) hCd hA hbranch hP
      rw [← hν_def] at hBS ed
      set d := baseData H0 E (1 / 𝔪) m.im pt ν₀ with hd_def
      obtain ⟨hJ0, hPρ, hZ, h4⟩ := hNode
      have hroot : RootState d :=
        passDiagNode_baseRoot hP.realSym hγ hY pt ν₀ hP.root
      have hinv : InvBound d (4 / 3) := by
        have h := hBS.2.2.2.2.2.2.1
        rwa [ed] at h
      have hsize : PolySize d 𝔟 a := hP.size
      have hdm : d.m = 𝔪 / m.im := by
        change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
        field_simp
      have hm9 : 𝔪 ^ (9 / 10 : ℝ) ≤ d.m := by
        rw [hdm, le_div_iff₀ hY]
        refine (mul_le_mul_of_nonneg_left hY10 (Real.rpow_nonneg h𝔪0.le _)).trans (le_of_eq ?_)
        rw [← Real.rpow_add h𝔪0, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one]
      have hJ9 : p.J ≤ 𝔪 ^ (9 / 10 : ℝ) :=
        hJ10.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num))
      have hβ : 0 < d.β := hroot.1
      have hβ1 : d.β ≤ 1 := by
        change m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) ≤ 1
        have h1 : remVar (1 / 𝔪) (gridTime g i) ≤ 1 / 𝔪 := by
          unfold remVar
          exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht0))
        have h2 : m.im ^ 2 ≤ 𝔪 := by
          refine (pow_le_pow_left₀ hY.le hY10 2).trans ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
          have h3 := Real.rpow_le_rpow_of_exponent_le h𝔪1
            (show (1 / 10 : ℝ) * ((2 : ℕ) : ℝ) ≤ 1 by norm_num)
          rwa [Real.rpow_one] at h3
        refine (mul_le_mul h2 h1 (mul_nonneg hγ.le (Real.exp_pos _).le) h𝔪0.le).trans ?_
        rw [mul_one_div_cancel h𝔪0.ne']
      have herr' := herr l d 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 hroot hinv hsize hJ0 hm9 hβ1 hZ q hqm
      -- the column moments
      have hrowJ : ∀ x', ∑ y, d.mass y * d.D x' y ^ 2 ≤ p.J := fun x' => by
        refine le_trans (le_of_eq ?_) (le_trans
          (le_ciSup (f := fun a' => ∑ b, d.mass b * d.rho a' b ^ (2 * 0) * d.D a' b ^ 2)
            (Set.finite_range _).bddAbove x') hJ0)
        simp
      have hmass : ∀ z, 0 ≤ d.mass z := fun z => ((field_markov d hroot).2.2.2.2.1 z).le
      have hρ0 := fourth_rho_nonneg d
      have hT1 : 1 ≤ 1 + κ' * d.β := le_add_of_nonneg_right (mul_nonneg
        (by rw [hκ']; split_ifs; exacts [le_rfl, hκ0]) hβ.le)
      have hsJ := Real.sqrt_nonneg p.J
      have hkey : fourthStep_V δ' q d x ≤ max 1 p.J * (1 + κ' * d.β) ∧
          colI d 2 (fun z => (δ' * d.rho x z) ^ q) x ≤
            (3 + Real.sqrt p.J + p.J) * (1 + κ' * d.β) := by
        rcases hq with h0 | ⟨h100, -⟩
        · have hκ0' : κ' = 0 := by rw [hκ', ite_eq_left h0]
          have hb : (fun z => (δ' * d.rho x z) ^ q) = fun _ => (1 : ℝ) := by
            funext z
            rw [h0, pow_zero]
          rw [hκ0', zero_mul, add_zero, mul_one, mul_one, hb]
          constructor
          · refine le_trans (le_of_eq ?_) ((hrowJ x).trans (le_max_right _ _))
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [h0, Nat.mul_zero, pow_zero, mul_one]
          · exact (fourthTests_colI_zero d hroot hrowJ x).trans (by linarith)
        · have hq0 : q ≠ 0 := by omega
          have hδq : δ' = fourth_delta p.Bs p.K₀ q := by
            rw [hδ', fourthTests_delta, ite_eq_right hq0]
          have hκq : κ' = κ := by rw [hκ', ite_eq_right hq0]
          have hT : 1 + κ' * d.β = rowB4 𝔪 j₀ (gridTime g i) := by
            rw [hκq, hκ_def, fourthTests_kappa]
            exact fourthStep_rowB4 H0 E hγ hY 𝔪 j₀ pt ν₀
          have hB : ∀ x', ∑ y, d.mass y * (fourth_delta p.Bs p.K₀ q * d.rho x' y) ^ (4 * q) *
              d.D x' y ^ 2 ≤ 1 + κ' * d.β := fun x' => by
            rw [hT]
            have h := h4 q h100 hqm x'
            rwa [one_mul] at h
          constructor
          · refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans hT1) (le_max_left _ _))
            rw [hδq]
            exact hB x
          · have h := fourthTests_colI d hroot (Bs := p.Bs) (K₀ := p.K₀) hBs
              (show 1 ≤ q by omega) hPρ hrowJ hT1 hB x
            rw [hδq]
            exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hT1))
      have hJd : (baseBranch H0 E (1 / 𝔪) m.im ν pt).J 0 ≤
          (baseBranch H0 E (1 / 𝔪) m.im ν pt).m := by
        rw [ed]
        exact hJ0.trans (hJ9.trans hm9)
      have hmaxJ : max 1 p.J ≤ 1 + p.J := max_le (by linarith) (by linarith)
      have hKT : fourthStep_V δ' q (baseBranch H0 E (1 / 𝔪) m.im ν pt) x +
          colI (baseBranch H0 E (1 / 𝔪) m.im ν pt) 2
            (fun z => (δ' * (baseBranch H0 E (1 / 𝔪) m.im ν pt).rho x z) ^ q) x ≤
          (4 + Real.sqrt p.J + 2 * p.J) * (1 + κ' * (baseBranch H0 E (1 / 𝔪) m.im ν pt).β) := by
        rw [ed]
        have h1 := hkey.1.trans (mul_le_mul_of_nonneg_right hmaxJ (zero_le_one.trans hT1))
        refine (add_le_add h1 hkey.2).trans (le_of_eq ?_)
        ring
      have hδ'0 : 0 ≤ δ' := (fourthTests_delta_mem hBs p.K₀ q).1.le
      have hκ'0 : 0 ≤ κ' := by rw [hκ']; split_ifs; exacts [le_rfl, hκ0]
      obtain ⟨-, hn⟩ := hdrift l H0 E (1 / 𝔪) m.im 𝔟 δ' κ' ν _ pt q x hBS hδ'0 hκ'0 hJd hKT
      rw [ed] at hn
      refine hn.trans ?_
      obtain ⟨hcolD, -⟩ := herr' x (1 + κ' * d.β) hT1
      have hVT : fourthStep_V δ' q d x / (1 + κ' * d.β) ≤ 1 + p.J := by
        rw [div_le_iff₀ (lt_of_lt_of_le one_pos hT1)]
        exact hkey.1.trans (mul_le_mul_of_nonneg_right hmaxJ (zero_le_one.trans hT1))
      have hVT0 : 0 ≤ fourthStep_V δ' q d x / (1 + κ' * d.β) :=
        div_nonneg (fourthStep_V_nonneg δ' q d hmass x) (zero_le_one.trans hT1)
      have h34 : (fourthStep_V δ' q d x / (1 + κ' * d.β)) ^ (3 / 4 : ℝ) ≤ 1 + p.J := by
        refine (Real.rpow_le_rpow hVT0 hVT (by norm_num)).trans ?_
        have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + p.J by linarith)
          (show (3 / 4 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at h
      have hcolD0 : 0 ≤ colD d 2 (fun z => (δ' * d.rho x z) ^ q) x (1 + κ' * d.β) := by
        unfold colD
        exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hT1) _)
          (Real.iSup_nonneg fun θ => fourthTests_wNorm_nonneg _ hmass _)
      have hsqrt : Real.sqrt (d.J 0 / d.m) ≤ 𝔪 ^ (-(1 / 12 : ℝ)) := by
        have h1 : d.J 0 / d.m ≤ 𝔪 ^ (-(1 / 6 : ℝ)) := by
          have h2 : d.J 0 / d.m ≤ 𝔪 ^ (1 / 10 : ℝ) / 𝔪 ^ (9 / 10 : ℝ) :=
            div_le_div₀ (Real.rpow_nonneg h𝔪0.le _) (hJ0.trans hJ10)
              (Real.rpow_pos_of_pos h𝔪0 _) hm9
          refine h2.trans ?_
          rw [← Real.rpow_sub h𝔪0]
          exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
        refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔪0.le]
        norm_num
      have h12 : 0 ≤ 𝔪 ^ (-(1 / 12 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
      refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h34 (by norm_num)) hcolD hcolD0
        (by positivity)) (mul_le_mul_of_nonneg_left hsqrt hCst.le)).trans ?_
      rw [← add_mul]
      refine (mul_le_mul_of_nonneg_right h416 h12).trans (le_of_eq ?_)
      rw [← Real.rpow_add h𝔪0]
      norm_num
    -- the bracket at a site
    have hsite : ∀ x, g.stepVarN (1 / 𝔪) i * ∑ y, ‖D y x x‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) := by
      intro x
      have hrem : 0 < remVar (1 / 𝔪) pt.2 := mul_pos hγ (Real.exp_pos _)
      have hnc : ∀ y, ‖noiseCoef (1 / 𝔪) (Xf x) pt y‖ ^ 2 =
          remVar (1 / 𝔪) pt.2 * ‖D y x x‖ ^ 2 := by
        intro y
        rw [noiseCoef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hrem.le, hDdiag]
      have h1 : remVar (1 / 𝔪) pt.2 * ∑ y, ‖D y x x‖ ^ 2 ≤ θ := by
        rw [Finset.mul_sum]
        simp_rw [← hnc]
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hnoise x) 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
        refine h2.trans (le_of_eq ?_)
        rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
        norm_num
      obtain ⟨-, hv⟩ := stb_stepVar g hγ.le i
      have h2 : 0 ≤ gridTime g (i + 1) - gridTime g i :=
        sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
      have h3 : 0 ≤ ∑ y, ‖D y x x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc g.stepVarN (1 / 𝔪) i * ∑ y, ‖D y x x‖ ^ 2
          ≤ remVar (1 / 𝔪) (gridTime g i) * (gridTime g (i + 1) - gridTime g i) *
              ∑ y, ‖D y x x‖ ^ 2 := mul_le_mul_of_nonneg_right hv h3
        _ = remVar (1 / 𝔪) pt.2 * (∑ y, ‖D y x x‖ ^ 2) *
              (gridTime g (i + 1) - gridTime g i) := by
            rw [hpt_def]
            ring
        _ ≤ θ * (gridTime g (i + 1) - gridTime g i) := mul_le_mul_of_nonneg_right h1 h2
    have hsum : ∀ (F : Site l → Site l → ℂ), (∀ y x, ‖F y x‖ = ‖D y x x‖ * ‖w x‖) →
        g.stepVarN (1 / 𝔪) i * ∑ y, ∑ x, ‖F y x‖ ^ 2 ≤
          θ * (gridTime g (i + 1) - gridTime g i) * ∑ x, ‖w x‖ ^ 2 := by
      intro F hF'
      have h1 : ∑ y, ∑ x, ‖F y x‖ ^ 2 = ∑ x, (∑ y, ‖D y x x‖ ^ 2) * ‖w x‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by rw [hF', mul_pow]
      rw [h1, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsite x) (sq_nonneg _)
    refine ⟨hsum (fun y x => (D y *ᵥ w) x) fun y x => ?_,
      hsum (fun y x => ((D y)ᴴ *ᵥ w) x) fun y x => ?_⟩
    · rw [hD_mulVec, norm_mul]
    · rw [hD_conj, norm_mul, norm_star]
  have hhess : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a' a'' y y' : Site l,
      ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i)
        (gridX g (1 / 𝔪) i ω) a' a'' y y'‖ ≤ K := fun X hX ω i hji hib a' a'' y y' =>
    (hsm j hj X hX ω i hji hib a' a'').2 y y'
  obtain ⟨-, hT⟩ := stb_stage (l := l) g hdiv hj h𝔟1.le h𝔪1 hl2
  have hfail := stb_stageFail (l := l) P E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY.ne' h𝔪0 OK hOK
    obs obs hobs hobs (tol := 𝔟 ^ (-(dExp / 200))) (tolχ := V ^ (-(4 : ℝ))) (θ := θ)
    (T := 2 * L₀) (K := K) (M := 1 / 𝔪 * g.mesh) j (Real.rpow_pos_of_pos h𝔟0 _)
    (Real.rpow_pos_of_pos hV0 _) hθ0 (by linarith) hT (fun i => stb_stepVar_mesh g hγ.le i)
    (hd j hj) (hd2 j hj) hbr hhess
  rw [hset j]
  refine stb_jfb_le ?_ hfail
  have hmesh0 : 0 ≤ g.mesh := by
    have h1 := (stb_stepVar_mesh g hγ.le 0)
    have h2 := (stb_stepVar g hγ.le 0).1
    have h3 := h2.trans h1
    exact nonneg_of_mul_nonneg_right h3 hγ
  have hdraw : 2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
      Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-p.DS) / 192 := by
    have hC : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪 ^ 2 :=
      hC12.trans (le_self_pow₀ h𝔪1 (by norm_num))
    refine (stb_rate_draw (l := l) g h𝔪1 (DS := p.DS + 1) hC h𝔪V hmesh (by linarith)
      (by linarith) (k j) (k (j + 1))).trans ?_
    have h1 : 𝔪 ^ (-(p.DS + 1)) = 𝔪 ^ (-p.DS) / 𝔪 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (show (192 : ℝ) ≤ 𝔪 * 12 by linarith)
      (Real.rpow_nonneg h𝔪0.le (-p.DS))
    linarith
  have hlen0 : (0 : ℝ) ≤ (obs.length : ℝ) := Nat.cast_nonneg _
  have hlen : (obs.length : ℝ) ≤ 𝔪 := by
    refine le_trans ?_ hlm
    exact_mod_cast fourthTests_list_length (l := l) p κ
  have hVB : V ≤ 𝔪 ^ (2 * B₀ + 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    congr 1
    push_cast
    ring
  have hprim' := hprim 𝔟 V _ h𝔟0 h𝔟2 hV0.le hVB hlen0 hlen
  have hKsq : K ^ 2 ≤ cK * V ^ Ec := by
    have hB0 : 0 ≤ Cd + 16 := by linarith
    have e2 : (V ^ (A + 2)) ^ (28 * p.lmax + 36) = V ^ Ec := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le, hEc]
      congr 1
      push_cast
      ring
    have e3 : K ^ 2 = cK * V ^ Ec := by
      rw [← e2, hK, hcK]
      generalize Cd + 16 = X
      generalize V ^ (A + 2) = Y
      ring
    exact e3.le
  have hchaos' := hchaos V g.mesh Ag _ K hl2 hmesh0 hmesh hAg hlen0 (hlen.trans h𝔪V) hKsq
  have hcard : (Fintype.card (Site l) : ℝ) = V := stb_card
  rw [hcard] at hdraw ⊢
  have hfin : 𝔪 ^ (-p.DS) / 192 + 𝔪 ^ (-p.DS) / 192 + 𝔪 ^ (-p.DS) / 192 =
      𝔪 ^ (-p.DS) / 64 := by ring
  rw [← hfin]
  exact add_le_add (add_le_add hdraw hprim') hchaos'

end Anderson2D.Stage
