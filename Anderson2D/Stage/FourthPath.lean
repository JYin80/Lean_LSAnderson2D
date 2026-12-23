module

public import Anderson2D.Stage.FourthTests
public import Anderson2D.Stage.FourthTail
public import Anderson2D.Stage.PassDiagCompare

/-!
# The column moments along a stage: the grid step, the barrier and the jump

For §14.8 of Proposition 8 [wa:prop]. The column moments are `∫D_xz² dc_z` (order `0`) and
`X = B₄⁻¹∫(δ_lρ_xz)^{4l}D_xz² dc_z`, `100 ≤ l ≤ l_max`. This module gives, for one grid step of
a stage, their increment with the drift bounds and the test terms; the test bounds over windows;
the discrete barrier; and the change of a weighted column moment at a join.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The counting norms -/

/-- `‖x‖_{p,c} ≥ 0`. -/
private theorem fourthPath_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖x‖_{p,c} = (Σ (c^{1/p − 1/2}|x|)^p)^{1/p}`. -/
private theorem fourthPath_wNorm_eq {p : ℝ} (hp : 0 < p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) :
    wNorm p c x = (∑ a, (c a ^ (1 / p - 1 / 2) * ‖x a‖) ^ p) ^ (1 / p) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
  congr 2
  field_simp

/-- Comparison of two counting-vector norms from a pointwise bound of the terms. -/
private theorem fourthPath_wNorm_cmp {p : ℝ} (hp : 0 < p) {c c' : Site l → ℝ} {k : ℝ} (hk : 0 ≤ k)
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

/-- Minkowski's inequality for `p ≥ 1`. -/
private theorem fourthPath_wNorm_add {p : ℝ} (hp : 1 ≤ p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (u v : Site l → ℂ) : wNorm p c (u + v) ≤ wNorm p c u + wNorm p c v := by
  have hp0 : 0 < p := by linarith
  rw [fourthPath_wNorm_eq hp0 hc, fourthPath_wNorm_eq hp0 hc, fourthPath_wNorm_eq hp0 hc]
  have h := Real.Lp_add_le Finset.univ (fun a => c a ^ (1 / p - 1 / 2) * ‖u a‖)
    (fun a => c a ^ (1 / p - 1 / 2) * ‖v a‖) hp
  have h1 : ∀ a, 0 ≤ c a ^ (1 / p - 1 / 2) * ‖u a‖ := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  have h2 : ∀ a, 0 ≤ c a ^ (1 / p - 1 / 2) * ‖v a‖ := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  have h3 : ∀ a, 0 ≤ c a ^ (1 / p - 1 / 2) * ‖u a‖ + c a ^ (1 / p - 1 / 2) * ‖v a‖ := fun a =>
    add_nonneg (h1 a) (h2 a)
  simp only [abs_of_nonneg (h1 _), abs_of_nonneg (h2 _), abs_of_nonneg (h3 _)] at h
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)) _) ?_
    (by positivity)) h
  refine Finset.sum_le_sum fun a _ => Real.rpow_le_rpow (mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)) ?_ hp0.le
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (hc a).le _)

/-- At a symmetric `C` with positive masses the weighted column moment is the fourth power of
`‖[(δρ_x·)^n]Y_x‖_{4,c}`, `Y_x = Ce_x/√(𝔪c_x)`, §14.8 of Proposition 8 [wa:prop]. -/
theorem fourthPath_V_wNorm (d : RespData l) (hm : 0 < d.m) (hmass : ∀ x, 0 < d.mass x)
    (hC : ∀ x z, d.C x z = d.C z x) (δ : ℝ) (n : ℕ) (x : Site l) :
    fourthStep_V δ n d x =
      wNorm 4 d.mass (fun z => (((δ * d.rho x z) ^ n : ℝ) : ℂ) * Stage.colY d x z) ^ 4 := by
  rw [fourthTests_w4 (fun a => (hmass a).le)]
  unfold fourthStep_V
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : 0 < d.m * d.mass x := mul_pos hm (hmass x)
  have h2 := (hmass x).ne'
  have h3 := (hmass z).ne'
  have h4 := hm.ne'
  have e : ‖Stage.colY d x z‖ = ‖d.C x z‖ / Real.sqrt (d.m * d.mass x) := by
    rw [hC x z, Stage.colY, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs : Real.sqrt (d.m * d.mass x) ^ 4 = (d.m * d.mass x) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt h1.le]
  have hb : ‖(((δ * d.rho x z) ^ n : ℝ) : ℂ)‖ ^ 4 = (δ * d.rho x z) ^ (4 * n) := by
    rw [Complex.norm_real, Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩, ← pow_mul]
    congr 1
    omega
  rw [norm_mul, mul_pow ‖(((δ * d.rho x z) ^ n : ℝ) : ℂ)‖, hb, e, div_pow, hs]
  simp only [RespData.D]
  field_simp

/-! ### The column terms -/

/-- At a positive solution `C` and `D` are symmetric, the masses positive and the rows of `P`
sum to one. -/
theorem fourthPath_root (d : RespData l) (hd : RootState d) :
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

/-- With `b = (δ_lρ_a·)^l`, `l ≥ 1`: `𝓘 ≤ (3 + √J)B` when `∫D_x² dc ≤ J`,
`∫D_xyρ_xy dc ≤ max(1, K₀)` and `∫b⁴D_x² dc ≤ B` with `B ≥ 1`. -/
private theorem fourthPath_colI (d : RespData l) (hd : RootState d) {Bs K₀ J B : ℝ} (hBs : 0 ≤ Bs)
    {n : ℕ} (hn : 1 ≤ n) (hM : ∀ x, ∑ y, d.P x y * d.rho x y ≤ max 1 K₀)
    (hJ : ∀ x, ∑ y, d.mass y * d.D x y ^ 2 ≤ J) (hB1 : 1 ≤ B)
    (hB : ∀ x, ∑ y, d.mass y * (fourth_delta Bs K₀ n * d.rho x y) ^ (4 * n) * d.D x y ^ 2 ≤ B)
    (a : Site l) :
    colI d 2 (fun y => (fourth_delta Bs K₀ n * d.rho a y) ^ n) a ≤ (3 + Real.sqrt J) * B := by
  obtain ⟨-, hc, hDs, hrow⟩ := fourthPath_root d hd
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
private theorem fourthPath_colI_zero (d : RespData l) (hd : RootState d) {J : ℝ}
    (hJ : ∀ x, ∑ y, d.mass y * d.D x y ^ 2 ≤ J) (a : Site l) :
    colI d 2 (fun _ => 1) a ≤ J := by
  obtain ⟨-, hc, hDs, hrow⟩ := fourthPath_root d hd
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

/-! ### The change of a column moment at a join -/

/-- The weighted column norm across a jump (Proposition 9 [co:jump]): if the jump keeps `𝔪`
and `β` and moves the field by `|ν⁺ − ν| ≤ |y|T` with `T ≤ 1/2`, and the weighted column moves by
`‖b(Y⁺_x − Y_x)‖_{4,c⁺} ≤ q`, then `‖bY⁺_x‖_{4,c⁺} ≤ (1 + T)‖bY_x‖_{4,c} + q`. -/
theorem fourthPath_join (d d' : RespData l) (hc : ∀ a, 0 < d.mass a)
    (hc' : ∀ a, 0 < d'.mass a) (hm : d'.m = d.m) (hβ : d'.β = d.β) {T q : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / 2) (hν : ∀ a, ‖d'.ν a - d.ν a‖ ≤ |d.y a| * T) (x : Site l)
    (b : Site l → ℂ)
    (hcol : wNorm 4 d'.mass (fun z => b z * (Stage.colY d' x z - Stage.colY d x z)) ≤ q) :
    wNorm 4 d'.mass (fun z => b z * Stage.colY d' x z) ≤
      (1 + T) * wNorm 4 d.mass (fun z => b z * Stage.colY d x z) + q := by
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
      simp only [RespData.mass, RespData.h, hm, hβ]
    have hh : 0 ≤ d.h := by
      have h1 := hc z
      simp only [RespData.mass] at h1
      by_contra hneg
      have hneg : d.h < 0 := not_le.1 hneg
      have := mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg (d.y z))
      linarith
    rw [hmz]
    simp only [RespData.mass]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh]
  have hkey : (1 : ℝ) ≤ (1 + T) ^ 4 * (1 - T) ^ 2 := by
    have h0 : 0 ≤ 1 - T - T ^ 2 := by nlinarith
    have h1 : 1 ≤ (1 + T) ^ 2 * (1 - T) := by nlinarith [mul_nonneg hT0 h0]
    have h2 : (1 + T) ^ 4 * (1 - T) ^ 2 = ((1 + T) ^ 2 * (1 - T)) ^ 2 := by ring
    rw [h2]
    nlinarith
  have h1 : wNorm 4 d'.mass (fun z => b z * Stage.colY d x z) ≤
      (1 + T) * wNorm 4 d.mass (fun z => b z * Stage.colY d x z) := by
    refine fourthPath_wNorm_cmp (by norm_num) (by linarith) (fun z => ?_) hc hc'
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
  have e : (fun z => b z * Stage.colY d' x z) = (fun z => b z * Stage.colY d x z) +
      fun z => b z * (Stage.colY d' x z - Stage.colY d x z) := by
    funext z
    simp only [Pi.add_apply]
    ring
  rw [e]
  refine (fourthPath_wNorm_add (by norm_num) hc' _ _).trans ?_
  linarith

/-! ### The discrete barrier -/

/-- The discrete barrier of §14.8 of Proposition 8 [wa:prop] on the nodes `i₀ ≤ i ≤ K`: if every
window `s ≤ e` satisfies `X_e ≤ X_s + ∑_{s ≤ i < e} τ_i(c − aX_i) + η` with `a > 0`, `X ≥ 0`,
`τ ≥ 0` and `τ_i c ≤ δ`, `δ ≥ 0`, then `X_e ≤ max(X_{i₀}, c/a) + δ + η` at every node. -/
theorem fourthPath_barrier {i₀ K : ℕ} {X τ : ℕ → ℝ} {a c δ η : ℝ} (ha : 0 < a)
    (hX : ∀ i, i₀ ≤ i → i < K → 0 ≤ X i) (hτ : ∀ i, 0 ≤ τ i) (hδ0 : 0 ≤ δ)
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
      have := mul_nonneg (hτ s) (mul_nonneg ha.le (hX s hs0.1 (by omega)))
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

/-! ### The observables of a state -/

/-- The observable of order `n` of the stage tests of §14.8 of Proposition 8 [wa:prop]:
`∫D_xz² dc_z` for `n = 0`, `∫(δ_nρ_xz)^{4n}D_xz² dc_z / (1 + κβ)` for `n ≥ 1`. -/
def fourthPath_obs (p : FourthTests_Cst) (𝔪 : ℝ) (m : ℂ) (j₀ : ℝ) (n : ℕ) (d : RespData l) :
    Matrix (Site l) (Site l) ℂ :=
  fourthStep_obs (fourthTests_delta p.Bs p.K₀ n) n
    (if n = 0 then 0 else fourthTests_kappa 𝔪 m.im j₀) d

/-- The value of the observable of order `n` at `x`. -/
def fourthPath_X (p : FourthTests_Cst) (𝔪 : ℝ) (m : ℂ) (j₀ : ℝ) (n : ℕ) (d : RespData l)
    (x : Site l) : ℝ :=
  (fourthPath_obs p 𝔪 m j₀ n d x x).re

/-- The reference level of the order `n`: `1` for `n = 0`, `B₄(s)` for `n ≥ 1`. -/
def fourthPath_level (𝔪 j₀ s : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else rowB4 𝔪 j₀ s

/-- The reference level is at least one. -/
theorem fourthPath_one_le_level {𝔪 : ℝ} (h𝔪 : 0 ≤ 𝔪) (j₀ s : ℝ) (n : ℕ) :
    1 ≤ fourthPath_level 𝔪 j₀ s n := by
  unfold fourthPath_level
  split_ifs
  exacts [le_rfl, fourth_one_le_rowB4 h𝔪 j₀ s]

/-- At the base data of a node the observable of order `n` is the column moment over the
reference level at the node time. -/
theorem fourthPath_X_base (p : FourthTests_Cst) (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ)
    {𝔪 : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (j₀ : ℝ) (n : ℕ)
    (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) (x : Site l) :
    fourthPath_X p 𝔪 m j₀ n (baseData H0 E (1 / 𝔪) m.im q w) x =
      fourthStep_V (fourthTests_delta p.Bs p.K₀ n) n (baseData H0 E (1 / 𝔪) m.im q w) x /
        fourthPath_level 𝔪 j₀ q.2 n := by
  have e : 1 + (if n = 0 then 0 else fourthTests_kappa 𝔪 m.im j₀) *
      (baseData H0 E (1 / 𝔪) m.im q w).β = fourthPath_level 𝔪 j₀ q.2 n := by
    unfold fourthPath_level
    split_ifs with h
    · ring
    · exact fourthStep_rowB4 H0 E (one_div_pos.2 h𝔪) hY 𝔪 j₀ q w
  unfold fourthPath_X fourthPath_obs fourthStep_obs
  rw [diagonal_apply_eq, Complex.ofReal_re, e]

/-- The column moment of order `0` is at most `J₀`. -/
theorem fourthPath_V_zero_le (d : RespData l) (x : Site l) : fourthStep_V 1 0 d x ≤ d.J 0 := by
  have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
    (Set.finite_range _).bddAbove x
  refine le_trans (le_of_eq ?_) h
  unfold fourthStep_V
  simp

/-- A bound of the column moments of order `0` at every `x` bounds `J₀`. -/
theorem fourthPath_J_zero_le (d : RespData l) {J : ℝ} (h : ∀ x, fourthStep_V 1 0 d x ≤ J) :
    d.J 0 ≤ J := by
  refine ciSup_le fun a => le_trans (le_of_eq ?_) (h a)
  unfold fourthStep_V
  simp

/-- The column moment and `𝓘` at a state with the node condition of §14.8: with `K = 4 + √J + 2J`,
`V + 𝓘 ≤ K·level` and `𝓘 ≤ (3 + √J + J)·level`. -/
theorem fourthPath_column (p : FourthTests_Cst) (hp : p.OK) {𝔪 j₀ s : ℝ} (h𝔪 : 0 ≤ 𝔪)
    (d : RespData l) (hd : RootState d) (hN : fourthTests_node p 𝔪 (rowB4 𝔪 j₀ s) d) {n : ℕ}
    (hn : n = 0 ∨ 100 ≤ n ∧ n ≤ p.lmax) (x : Site l) :
    let b : Site l → ℝ := fun z => (fourthTests_delta p.Bs p.K₀ n * d.rho x z) ^ n
    colI d 2 b x ≤ (3 + Real.sqrt p.J + p.J) * fourthPath_level 𝔪 j₀ s n ∧
      fourthStep_V (fourthTests_delta p.Bs p.K₀ n) n d x + colI d 2 b x ≤
        (4 + Real.sqrt p.J + 2 * p.J) * fourthPath_level 𝔪 j₀ s n := by
  intro b
  obtain ⟨hBs, hJ0, -⟩ := hp
  obtain ⟨hNJ, hNM, -, hN4⟩ := hN
  have hsJ := Real.sqrt_nonneg p.J
  have hJx : ∀ z, ∑ y, d.mass y * d.D z y ^ 2 ≤ p.J := by
    intro z
    have h := (fourthPath_V_zero_le d z).trans hNJ
    simpa [fourthStep_V] using h
  rcases hn with rfl | ⟨h100, hmax⟩
  · have hb : b = fun _ => 1 := by
      funext z
      simp [b]
    have hδ : fourthTests_delta p.Bs p.K₀ 0 = 1 := rfl
    have hV : fourthStep_V (fourthTests_delta p.Bs p.K₀ 0) 0 d x ≤ p.J := by
      rw [hδ]
      exact (fourthPath_V_zero_le d x).trans hNJ
    have hI := fourthPath_colI_zero d hd hJx x
    have hlev : fourthPath_level 𝔪 j₀ s 0 = 1 := rfl
    rw [hb, hlev]
    exact ⟨by linarith, by linarith⟩
  · have hn0 : n ≠ 0 := by omega
    have hδ : fourthTests_delta p.Bs p.K₀ n = fourth_delta p.Bs p.K₀ n := by
      simp [fourthTests_delta, hn0]
    have hlev : fourthPath_level 𝔪 j₀ s n = rowB4 𝔪 j₀ s := by simp [fourthPath_level, hn0]
    have hB1 : 1 ≤ rowB4 𝔪 j₀ s := fourth_one_le_rowB4 h𝔪 j₀ s
    have hVx : ∀ z, fourthStep_V (fourth_delta p.Bs p.K₀ n) n d z ≤ rowB4 𝔪 j₀ s := by
      intro z
      have h := hN4 n h100 hmax z
      rwa [one_mul] at h
    have hI := fourthPath_colI d hd hBs (by omega : 1 ≤ n) hNM hJx hB1 hVx x
    have hb : b = fun y => (fourth_delta p.Bs p.K₀ n * d.rho x y) ^ n := by
      funext z
      simp [b, hδ]
    rw [hb, hlev, hδ]
    have hV := hVx x
    have h1 : 0 ≤ p.J * rowB4 𝔪 j₀ s := mul_nonneg hJ0.le (by linarith)
    have h2 : 0 ≤ Real.sqrt p.J * rowB4 𝔪 j₀ s := mul_nonneg hsJ (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩

/-! ### The grid step -/

/-- The primitive term of one grid step of the observable of order `n` of stage `J`. -/
def fourthPath_P (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (J : ℕ) (p : FourthTests_Cst) (j₀ : ℝ) (n' q : ℕ)
    (x : Site l) : ℝ :=
  (gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J
    (fun _ d => fourthPath_obs p 𝔪 m j₀ n' d)) ω q (q + 1) x x).re

/-- The second-order term of one grid step of the observable of order `n` of stage `J`. -/
def fourthPath_H (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (J : ℕ) (p : FourthTests_Cst) (j₀ : ℝ) (n' q : ℕ)
    (x : Site l) : ℝ :=
  let F := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J (fun _ d => fourthPath_obs p 𝔪 m j₀ n' d)
  let w : Site l → ℂ := fun y => ((drawAt ω q y : ℝ) : ℂ)
  (((g.stepVarN (1 / 𝔪) q / 2 : ℝ) : ℂ) *
    (w ⬝ᵥ (stageHess (F q) (gridX g (1 / 𝔪) q ω) x x *ᵥ w) -
      (stageHess (F q) (gridX g (1 / 𝔪) q ω) x x).trace)).re

/-- The bound `6(3 + √J + J) + 2` of the drift plus the step remainder of every order. -/
def fourthPath_Gmax (J : ℝ) : ℝ := 6 * (3 + Real.sqrt J + J) + 2

/-- `C(2 + log 𝔪) ≤ 𝔪^{1/10}` for large `𝔪`. -/
private theorem fourthPath_log_small (C : ℝ) :
    ∀ᶠ 𝔪 : ℝ in atTop, C * (2 + Real.log 𝔪) ≤ 𝔪 ^ (1 / 10 : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 10 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => x ^ (-(1 / 10 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 := ((h2.const_mul (2 * C)).add (h1.const_mul C))
  rw [mul_zero, mul_zero, add_zero] at h3
  filter_upwards [h3.eventually_le_const (zero_lt_one' ℝ), eventually_gt_atTop (0 : ℝ)]
    with x hx h0
  have h4 : 0 < x ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos h0 _
  have e : C * (2 + Real.log x) = (2 * C * x ^ (-(1 / 10 : ℝ)) +
      C * (Real.log x / x ^ (1 / 10 : ℝ))) * x ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_neg h0.le]
    field_simp
  rw [e]
  exact (mul_le_mul_of_nonneg_right hx h4.le).trans_eq (one_mul _)

/-- The errors of the column drift are at most one for large `𝔪`. -/
private theorem fourthPath_err_small (C J : ℝ) (hJ : 0 ≤ J) :
    ∀ᶠ 𝔪 : ℝ in atTop, C * (𝔪 ^ (-(1 / 4 : ℝ)) + (𝔪 ^ (-(1 / 4 : ℝ))) ^ 2 +
      (1 + Real.log (2 * 𝔪)) * Real.sqrt (J / 𝔪 ^ (9 / 10 : ℝ))) ≤ 1 := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun x : ℝ => x ^ (-(9 / 20 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 : Tendsto (fun x : ℝ => Real.log x / x ^ (9 / 20 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).tendsto_div_nhds_zero
  have h4 := ((h1.add (h1.pow 2)).add
    (((h2.const_mul (1 + Real.log 2)).add h3).const_mul (Real.sqrt J))).const_mul C
  simp only [mul_zero, add_zero, zero_pow two_ne_zero] at h4
  filter_upwards [h4.eventually_le_const (zero_lt_one' ℝ), eventually_gt_atTop (0 : ℝ)]
    with x hx h0
  refine le_trans (le_of_eq ?_) hx
  have e : Real.sqrt (J / x ^ (9 / 10 : ℝ)) = Real.sqrt J * x ^ (-(9 / 20 : ℝ)) := by
    rw [Real.sqrt_div hJ, Real.rpow_neg h0.le, div_eq_mul_inv, Real.sqrt_eq_rpow (x ^ _),
      ← Real.rpow_mul h0.le]
    norm_num
  have e2 : Real.log x / x ^ (9 / 20 : ℝ) = Real.log x * x ^ (-(9 / 20 : ℝ)) := by
    rw [Real.rpow_neg h0.le, div_eq_mul_inv]
  rw [e, e2, Real.log_mul two_ne_zero h0.ne']
  ring

/-- The numerics of one grid step of §14.8: with `V ≥ 1`, `2C₁ < V²`, a mesh `τ ≤ V^{−A_g}` with
`A_g` large and a field increment `Z ≤ v^{5/12}`, `v ≤ τ`, the step stays in the expansion ball
and the remainder is at most `τ`. -/
private theorem fourthPath_num {V τ v C₁ A₁ a Ag Z : ℝ} (hV : 1 ≤ V) (hC₁ : 1 ≤ C₁)
    (hV2 : 2 * C₁ < V ^ 2) (hA₁ : 0 ≤ A₁) (hAg1 : 4 * (A₁ + 2) ≤ Ag)
    (hAg2 : 3 * (A₁ + a + 2) ≤ Ag) (hτ0 : 0 < τ) (hτ : τ ≤ V ^ (-Ag)) (hv0 : 0 < v)
    (hvτ : v ≤ τ) (hZ0 : 0 ≤ Z) (hZ : Z ≤ v ^ (5 / 12 : ℝ)) :
    Z + τ < 1 / C₁ * V ^ (-A₁) * V ^ (-a) ∧
      C₁ * V ^ A₁ * (Z ^ 3 + τ ^ (3 / 2 : ℝ)) ≤ τ := by
  have hV0 : 0 < V := by linarith
  have hC0 : 0 < C₁ := by linarith
  have hτ1 : τ ≤ 1 := hτ.trans (Real.rpow_le_one_of_one_le_of_nonpos hV (by linarith))
  have hZτ : Z ≤ τ ^ (5 / 12 : ℝ) :=
    hZ.trans (Real.rpow_le_rpow hv0.le hvτ (by norm_num))
  have hττ : τ ≤ τ ^ (5 / 12 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (show (5 / 12 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have h512 : τ ^ (5 / 12 : ℝ) ≤ V ^ (-(A₁ + a + 2)) := by
    refine (Real.rpow_le_rpow hτ0.le hτ (by norm_num)).trans ?_
    rw [← Real.rpow_mul hV0.le]
    exact Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  have hsplit : V ^ (-(A₁ + a + 2)) = V ^ (-A₁) * V ^ (-a) * (V ^ 2)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_neg hV0.le, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
    congr 1
    ring
  have hV2inv : 2 * (V ^ 2)⁻¹ < C₁⁻¹ := by
    have h1 : 0 < V ^ 2 := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_lt_div_iff₀ h1 hC0]
    linarith
  have hP : 0 < V ^ (-A₁) * V ^ (-a) :=
    mul_pos (Real.rpow_pos_of_pos hV0 _) (Real.rpow_pos_of_pos hV0 _)
  constructor
  · calc Z + τ ≤ 2 * V ^ (-(A₁ + a + 2)) := by linarith [hττ.trans h512, hZτ.trans h512]
      _ = V ^ (-A₁) * V ^ (-a) * (2 * (V ^ 2)⁻¹) := by rw [hsplit]; ring
      _ < V ^ (-A₁) * V ^ (-a) * C₁⁻¹ := mul_lt_mul_of_pos_left hV2inv hP
      _ = 1 / C₁ * V ^ (-A₁) * V ^ (-a) := by ring
  · have h54 : Z ^ 3 ≤ τ ^ (5 / 4 : ℝ) := by
      refine (pow_le_pow_left₀ hZ0 hZτ 3).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
      norm_num
    have h32 : τ ^ (3 / 2 : ℝ) ≤ τ ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 (by norm_num)
    have h14 : τ ^ (1 / 4 : ℝ) ≤ V ^ (-(A₁ + 2)) := by
      refine (Real.rpow_le_rpow hτ0.le hτ (by norm_num)).trans ?_
      rw [← Real.rpow_mul hV0.le]
      exact Real.rpow_le_rpow_of_exponent_le hV (by linarith)
    have e54 : τ ^ (5 / 4 : ℝ) = τ ^ (1 / 4 : ℝ) * τ := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hτ0, Real.rpow_one]
    have hVA : V ^ A₁ * V ^ (-(A₁ + 2)) = (V ^ 2)⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_neg hV0.le, ← Real.rpow_add hV0]
      congr 1
      ring
    have h2C : C₁ * (2 * (V ^ 2)⁻¹) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hV2inv.le hC0.le
      rwa [mul_inv_cancel₀ hC0.ne'] at h
    have hVA0 : 0 ≤ V ^ A₁ := Real.rpow_nonneg hV0.le _
    calc C₁ * V ^ A₁ * (Z ^ 3 + τ ^ (3 / 2 : ℝ))
        ≤ C₁ * V ^ A₁ * (2 * (V ^ (-(A₁ + 2)) * τ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0.le hVA0)
          have h := mul_le_mul_of_nonneg_right h14 hτ0.le
          rw [← e54] at h
          linarith
      _ = C₁ * (2 * (V ^ A₁ * V ^ (-(A₁ + 2)))) * τ := by ring
      _ = C₁ * (2 * (V ^ 2)⁻¹) * τ := by rw [hVA]
      _ ≤ 1 * τ := mul_le_mul_of_nonneg_right h2C hτ0.le
      _ = τ := one_mul _

/-- `0 ≤ E_b` of (8.3) at positive masses. -/
private theorem fourthPath_colE_nonneg (d : RespData l) (hmass : ∀ x, 0 < d.mass x)
    (b : Site l → ℝ) (a : Site l) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ colE d 2 b a T :=
  mul_nonneg (Real.rpow_nonneg hT _)
    (add_nonneg (fourthPath_wNorm_nonneg _ hmass _) (Real.sqrt_nonneg _))

/-- One grid step of the column moments of §14.8 of Proposition 8 [wa:prop] along stage `J`: at a
node `k_J ≤ q < k_{J+1}` under the stop, with the draws of the step bounded, the state at `q + 1`
is a positive solution and every observable `X` moves by at most `Δs·G + P + H`, with `P`, `H` the
primitive and second-order test terms; here `G ≤ 6(3 + √J + J) + 2`, and for `l ≥ 100` under
`J₀ ≤ B_* + 2` and `X ≤ 1` at every `x`, `G ≤ 17 − 2lX`. -/
theorem fourthPath_step (p : FourthTests_Cst) (hp : p.OK) (c₀ C₀ Ab B₀ Cp aρ : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hCp : 1 ≤ Cp) (haρ : 19 ≤ aρ) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
      (E CP C Δ Ag j₀ : ℝ) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → Δ ≤ 1 / 4 → Ag₀ ≤ Ag →
      g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    ∀ (ω : GridSpace (Site l) n Ωs) (J q : ℕ), k J ≤ q → q < k (J + 1) → q < n →
      gridTime g q ≤ 60 * Real.log 𝔪 → gridTime g (q + 1) ≤ 60 * Real.log 𝔪 →
      fourthTests_stop p E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP C Δ Cp j₀ m g (oneCell ℰ) k ω q →
      (∀ y, |drawAt ω q y| ≤ g.stepVarN (1 / 𝔪) q ^ (-(1 / 12 : ℝ))) →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω J q
    let d' := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω J (q + 1)
    RootState d' ∧
    ∀ n' : ℕ, n' = 0 ∨ 100 ≤ n' ∧ n' ≤ p.lmax → ∀ x : Site l,
      fourthPath_X p 𝔪 m j₀ n' d' x ≤ fourthPath_X p 𝔪 m j₀ n' d x +
          (gridTime g (q + 1) - gridTime g q) * fourthPath_Gmax p.J +
          fourthPath_P E 𝔪 𝔟 ρ m g ℰ k ω J p j₀ n' q x +
          fourthPath_H E 𝔪 𝔟 ρ m g ℰ k ω J p j₀ n' q x ∧
      (100 ≤ n' → d.J 0 ≤ p.Bs + 2 →
        (∀ z, fourthStep_V (fourthTests_delta p.Bs p.K₀ n') n' d z ≤
          rowB4 𝔪 j₀ (gridTime g q)) →
        fourthPath_X p 𝔪 m j₀ n' d' x ≤ fourthPath_X p 𝔪 m j₀ n' d x +
          (gridTime g (q + 1) - gridTime g q) * (17 - 2 * n' * fourthPath_X p 𝔪 m j₀ n' d x) +
          fourthPath_P E 𝔪 𝔟 ρ m g ℰ k ω J p j₀ n' q x +
          fourthPath_H E 𝔪 𝔟 ρ m g ℰ k ω J p j₀ n' q x) := by
  obtain ⟨hBs, hJ0, hDS, hδR, hζm, hbS, hbS1⟩ := id hp
  set a := Ab * (2 * B₀ + 64) with ha_def
  have ha : 0 < a := mul_pos (by linarith) (by linarith)
  obtain ⟨C₁, A₁, hC₁, hA₁, hexp⟩ := fourthStep_expand (4 / 3) (by norm_num) p.lmax
  obtain ⟨_, _, _, Agq, -, -, -, -, hpath⟩ :=
    passDiagPath_step c₀ C₀ Ab B₀ Cp aρ hc₀ hC₀ hAb hB₀ hCp haρ
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  obtain ⟨Cs1, hCs1, hdrift⟩ :=
    fourthStep_drift (4 / 3) a (4 + Real.sqrt p.J + 2 * p.J) (by norm_num) ha
  obtain ⟨Cs2, hCs2, hdrift1⟩ := fourthStep_drift_one (4 / 3) a (by norm_num) ha
  have herr := fourthTests_err (4 / 3) a Ab p.J p.δR p.ζm p.bS p.DS p.lmax
    (fourthTests_delta p.Bs p.K₀) (by norm_num) ha (lt_of_lt_of_le one_pos hAb) hJ0 hδR hζm hbS
    hbS1 hDS (fun n => (fourthTests_delta_mem hBs p.K₀ n).1.le)
  refine ⟨max Agq (max (4 * (A₁ + 2)) (3 * (A₁ + aρ + 2))), ?_⟩
  filter_upwards [fourthTests_stageNode p c₀ C₀ Ab B₀ hc₀ hC₀ hAb hB₀, hpath, herr,
    fourthPath_log_small C₀, fourthPath_err_small (Cs1 + Cs2) p.J hJ0.le,
    eventually_ge_atTop c₀⁻¹, eventually_gt_atTop (2 * C₁), eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).eventually_ge_atTop p.J]
    with 𝔪 hnode hpath𝔪 herr𝔪 hlog hsmall h𝔪c h𝔪C h𝔪2 h𝔪J
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs _ g E CP C Δ Ag j₀ ℰ k hk hs hΔ
    hAg hmesh ω J q hJq hqJ hqn hs0 hs1 hstop hdraw ρ d d'
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  set γ := 1 / 𝔪 with hγ_def
  have hγ : 0 < γ := one_div_pos.2 h𝔪0
  have hγ1 : γ ≤ 1 := by
    rw [hγ_def, div_le_one h𝔪0]
    exact h𝔪1
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hl𝔪 : 𝔪 ≤ (l : ℝ) := (le_self_pow₀ h𝔪1 (by norm_num : (32 : ℕ) ≠ 0)).trans hl32
  have hl1 : (1 : ℝ) ≤ l := h𝔪1.trans hl𝔪
  have h𝔪64 : 𝔪 ^ 64 ≤ V := by
    rw [hV, show (64 : ℕ) = 32 * 2 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hl32 2
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ h𝔪1 (by norm_num : (64 : ℕ) ≠ 0)).trans h𝔪64
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  have hC₁V : 2 * C₁ < V ^ 2 :=
    h𝔪C.trans_le (h𝔪V.trans (le_self_pow₀ hV1 two_ne_zero))
  have hY9 : m.im ≤ 𝔪 ^ (1 / 10 : ℝ) := hYhi.trans hlog
  have hYm : m.im ≤ 𝔪 := by
    refine hY9.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (1 / 10 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  -- the node
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have htq : 0 ≤ gridTime g q := stb_time_nonneg g q
  obtain ⟨ν₀, hν, hP, hdat, hN⟩ := hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g E aρ
    CP C Δ Cp j₀ ℰ k hk hs haρ hΔ hCp ω J q hJq hqJ htq hs0 hstop
  have hrootE : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω q = some ν₀ := by
    rw [← hcorr, ← stageRoot_eq_E]
    exact hν
  have hrun : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω J q = some ν₀ := by
    rw [stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω J q hJq hqJ, hrootE]
  have hpass : passDiagTests_stop E 𝔪 𝔟 ρ CP C Δ Cp m g ℰ k ω q := by
    refine ⟨by rw [hrootE]; rfl, ?_⟩
    rw [stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω q]
    exact hstop.2.1
  obtain ⟨ν, ν', hν1, hbs, hRS', -, -⟩ := hpath𝔪 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo hYhi hre n Ωs g
    E CP C Δ Ag ℰ k hk hs hΔ ((le_max_left _ _).trans hAg) hmesh ω J q hJq hqJ hqn htq hs0 hs1
    hpass hdraw
  obtain rfl : ν = ν₀ := Option.some.inj (hν1.symm.trans hrootE)
  have hrun' : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω J (q + 1) = some ν' := by
    rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω J q hJq, hrun]
    exact hbs
  set H0 := stageBaseE m.im ℰ ω (J + 1) with hH0
  set P0 : (Site l → ℝ) × ℝ := (gridX g γ q ω, gridTime g q) with hP0
  set P1 : (Site l → ℝ) × ℝ := (gridX g γ (q + 1) ω, gridTime g (q + 1)) with hP1
  have hd : d = baseData H0 E γ m.im P0 ν := by
    simp only [d, stageRunDataE, hrun, Option.getD_some, hH0, hP0, hγ_def]
  have hd' : d' = baseData H0 E γ m.im P1 ν' := by
    simp only [d', stageRunDataE, hrun', Option.getD_some, hH0, hP1, hγ_def]
  have hRSd' : RootState d' := by
    rw [hd']
    exact hRS'
  refine ⟨hRSd', fun n' hn' x => ?_⟩
  have hn'max : n' ≤ p.lmax := by
    rcases hn' with rfl | h
    exacts [Nat.zero_le _, h.2]
  -- the branch at the node
  obtain ⟨hbranch, hpU, hνp, -, -, -⟩ := hbr l H0 E γ V ρ P0 ν hP.realSym hP.γ_pos hP.side_le
    hP.beta_le hP.root hP.inv hP.cap hP.ρ_pos hP.ρ_le
  set nu := stepTestBound_nu H0 E γ ρ ν with hnu
  have hbase : baseBranch H0 E γ m.im nu P0 = d := by
    rw [hd]
    change baseData H0 E γ m.im P0 (nu P0) = _
    rw [show nu P0 = ν from hνp]
  have hmassPos := passDiagNode_mass_pos hP.γ_pos hP.Y_pos (Y := m.im) hP.root
  have hRS : RootState d := by
    rw [hd]
    exact passDiagNode_baseRoot hP.realSym hP.γ_pos hP.Y_pos P0 ν hP.root
  have hNd : fourthTests_node p 𝔪 (rowB4 𝔪 j₀ (gridTime g q)) d := by
    have h := hN
    rw [hdat] at h
    rw [hd]
    exact h
  have hInv : InvBound d (4 / 3) := by
    obtain ⟨-, -, eQ, -⟩ := passDiagCaps_base_eq H0 E γ hP.Y_pos P0 ν
    have h1 := (invBound_iff_opNormLe (branchData' H0 (1 / γ) E γ (fun _ => ν) P0) (4 / 3)
      (div_pos (mul_pos hP.γ_pos (Real.exp_pos _)) (one_div_pos.2 hP.γ_pos))
      (fun z => hP.root.2.2 z)).1 hP.inv
    rw [hd]
    refine (invBound_iff_opNormLe _ (4 / 3) (hmassPos (0, 0)).1 fun z => (hmassPos z).2.1).2 ?_
    rw [show analyticQ (baseData H0 E γ m.im P0 ν).G (baseData H0 E γ m.im P0 ν).β = _ from eQ]
    exact h1
  have hPS : PolySize d 𝔟 a := by
    rw [hd]
    exact hP.size
  have hBST : BranchState' H0 E γ m.im a (4 / 3) 𝔟 nu (stepTestBound_U V ρ P0) P0 :=
    ⟨hP.realSym, hP.γ_pos, hP.Y_pos, hP.one_lt, hbranch, hpU, by rw [hbase]; exact hInv,
      by rw [hbase]; exact hPS⟩
  -- the sizes of the state
  have hdm : d.m = 𝔪 / m.im := by
    rw [hd]
    change 1 / (γ * m.im) = _
    rw [hγ_def]
    field_simp
  have hdβ : d.β = m.im ^ 2 * (γ * Real.exp (-gridTime g q)) := by
    rw [hd]
    rfl
  have hm9 : 𝔪 ^ (9 / 10 : ℝ) ≤ d.m := by
    rw [hdm, le_div_iff₀ hY]
    refine (mul_le_mul_of_nonneg_left hY9 (Real.rpow_nonneg h𝔪0.le _)).trans (le_of_eq ?_)
    rw [← Real.rpow_add h𝔪0, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one]
  have hβ1 : d.β ≤ 1 := by
    have h1 : m.im ^ 2 ≤ 𝔪 := by
      refine (pow_le_pow_left₀ hY.le hY9 2).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      have h := Real.rpow_le_rpow_of_exponent_le h𝔪1
        (show (1 / 10 : ℝ) * ((2 : ℕ) : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at h
    have h2 : Real.exp (-gridTime g q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : γ * Real.exp (-gridTime g q) ≤ γ := mul_le_of_le_one_right hγ.le h2
    rw [hdβ]
    refine (mul_le_mul h1 h3 (mul_nonneg hγ.le (Real.exp_pos _).le) h𝔪0.le).trans (le_of_eq ?_)
    rw [hγ_def]
    field_simp
  obtain ⟨hNJ, hNM, hNZ, -⟩ := id hNd
  have hJm : d.J 0 ≤ d.m := hNJ.trans (h𝔪J.trans hm9)
  set δn := fourthTests_delta p.Bs p.K₀ n' with hδn
  set b : Site l → ℝ := fun z => (δn * d.rho x z) ^ n' with hb
  set T : ℝ := fourthPath_level 𝔪 j₀ (gridTime g q) n' with hT
  have hT1 : 1 ≤ T := fourthPath_one_le_level h𝔪0.le j₀ _ n'
  have hT0 : 0 < T := by linarith
  have hE : colE d 2 b x T ≤ 𝔪 ^ (-(1 / 4 : ℝ)) :=
    (herr𝔪 l d 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 hRS hInv hPS hNJ hm9 hβ1 hNZ n' hn'max x T hT1).2
  have hE0 : 0 ≤ colE d 2 b x T :=
    fourthPath_colE_nonneg d (fourthPath_root d hRS).2.1 b x hT0.le
  have h𝔟1 : 1 < 𝔟 := hP.one_lt
  have hlog𝔟 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1.le
  have herrall : ∀ Cs : ℝ, 0 ≤ Cs → Cs ≤ Cs1 + Cs2 →
      Cs * (colE d 2 b x T + colE d 2 b x T ^ 2 +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m)) ≤ 1 := by
    intro Cs h0 hle
    have h1 : Real.sqrt (d.J 0 / d.m) ≤ Real.sqrt (p.J / 𝔪 ^ (9 / 10 : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      exact div_le_div₀ hJ0.le hNJ (Real.rpow_pos_of_pos h𝔪0 _) hm9
    have h2 : 1 + Real.log 𝔟 ≤ 1 + Real.log (2 * 𝔪) := by
      linarith [Real.log_le_log h𝔟0 h𝔟2]
    have h3 : colE d 2 b x T + colE d 2 b x T ^ 2 +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m) ≤ 𝔪 ^ (-(1 / 4 : ℝ)) +
          (𝔪 ^ (-(1 / 4 : ℝ))) ^ 2 +
          (1 + Real.log (2 * 𝔪)) * Real.sqrt (p.J / 𝔪 ^ (9 / 10 : ℝ)) :=
      add_le_add (add_le_add hE (pow_le_pow_left₀ hE0 hE 2))
        (mul_le_mul h2 h1 (Real.sqrt_nonneg _)
          (by linarith [Real.log_le_log h𝔟0 h𝔟2]))
    have h4 : 0 ≤ colE d 2 b x T + colE d 2 b x T ^ 2 +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m) :=
      add_nonneg (add_nonneg hE0 (sq_nonneg _))
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    exact (mul_le_mul hle h3 h4 (by linarith)).trans hsmall
  -- the drift
  set X : (Site l → ℝ) × ℝ → ℂ := fun q' =>
    fourthStep_obs δn n' (if n' = 0 then 0 else fourthTests_kappa 𝔪 m.im j₀)
      (baseBranch H0 E γ m.im nu q') x x with hX
  set κ : ℝ := if n' = 0 then 0 else fourthTests_kappa 𝔪 m.im j₀ with hκ
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    split_ifs
    · exact le_rfl
    · unfold fourthTests_kappa
      positivity
  have hδmem := fourthTests_delta_mem hBs p.K₀ n'
  have hTd : 1 + κ * d.β = T := by
    have h : fourthPath_X p 𝔪 m j₀ n' d x = fourthStep_V δn n' d x / T := by
      rw [hd]
      exact fourthPath_X_base p H0 E h𝔪0 hY j₀ n' P0 ν x
    rw [hT]
    unfold fourthPath_level
    split_ifs with h0
    · simp [hκ, h0]
    · rw [hκ]
      simp only [h0, ite_false]
      rw [hd]
      exact fourthStep_rowB4 H0 E hγ hY 𝔪 j₀ P0 ν
  have hXd : fourthPath_X p 𝔪 m j₀ n' d x = fourthStep_V δn n' d x / T := by
    rw [hd]
    exact fourthPath_X_base p H0 E h𝔪0 hY j₀ n' P0 ν x
  have hcol := fourthPath_column p hp h𝔪0.le d hRS hNd hn' x
  have hKT : fourthStep_V δn n' d x + Warm.colI d 2 b x ≤
      (4 + Real.sqrt p.J + 2 * p.J) * (1 + κ * d.β) := by
    rw [hTd]
    exact hcol.2
  have hG1 : (gen γ X P0).re ≤ 6 * (3 + Real.sqrt p.J + p.J) + 1 := by
    have h := (hdrift l H0 E γ m.im 𝔟 δn κ nu (stepTestBound_U V ρ P0) P0 n' x hBST hδmem.1.le
      hκ0 (by rw [hbase]; exact hJm) (by rw [hbase]; exact hKT)).1
    rw [hbase] at h
    change (gen γ X P0).re ≤ -(2 * (n' : ℝ)) * (fourthStep_V δn n' d x / (1 + κ * d.β)) +
      6 * (Warm.colI d 2 b x / (1 + κ * d.β)) + Cs1 * (colE d 2 b x (1 + κ * d.β) +
        colE d 2 b x (1 + κ * d.β) ^ 2 + (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m)) at h
    rw [hTd] at h
    have h1 : Warm.colI d 2 b x / T ≤ 3 + Real.sqrt p.J + p.J := by
      rw [div_le_iff₀ hT0]
      exact hcol.1
    have h2 : 0 ≤ (n' : ℝ) * (fourthStep_V δn n' d x / T) :=
      mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (fourthStep_V_nonneg _ _ _ (fun z => ((fourthPath_root d hRS).2.1 z).le) _)
          hT0.le)
    have h3 := herrall Cs1 hCs1.le (by linarith)
    linarith
  -- the expansion over the step
  have hτ := passDiagPath_time_step g q
  set τ := gridTime g (q + 1) - gridTime g q with hτdef
  set v := g.stepVarN γ q with hv
  have hτ0 : 0 < τ := by
    have h : gridTime g q < gridTime g (q + 1) := by
      unfold gridTime
      refine g.strictMono (Fin.mk_lt_mk.2 ?_)
      omega
    linarith
  have hvdef : v = remVar γ (gridTime g q) - remVar γ (gridTime g (q + 1)) := by
    have e1 : gridTime g q = g.time (⟨q, hqn⟩ : Fin n).castSucc := by
      unfold gridTime
      congr 1
      exact Fin.ext (min_eq_left hqn.le)
    have e2 : gridTime g (q + 1) = g.time (⟨q, hqn⟩ : Fin n).succ := by
      unfold gridTime
      congr 1
      exact Fin.ext (min_eq_left hqn)
    rw [e1, e2, hv]
    unfold GridNodes.stepVarN GridNodes.stepVar
    rw [dite_eq_left hqn]
  have hv0 : 0 < v := by
    rw [hvdef]
    unfold remVar
    refine sub_pos.2 (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hγ)
  have hvτ : v ≤ τ := by
    have h1 : Real.exp (-gridTime g q) - Real.exp (-gridTime g (q + 1)) ≤ τ := by
      have e : Real.exp (-gridTime g (q + 1)) = Real.exp (-gridTime g q) * Real.exp (-τ) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2 := Real.add_one_le_exp (-τ)
      have h3 : Real.exp (-gridTime g q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h4 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h5 : Real.exp (-gridTime g q) * (1 - Real.exp (-τ)) ≤ 1 * τ :=
        mul_le_mul h3 (by linarith) (by linarith) zero_le_one
      rw [e]
      linarith
    have h2 : 0 ≤ Real.exp (-gridTime g q) - Real.exp (-gridTime g (q + 1)) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
    rw [hvdef]
    unfold remVar
    rw [← mul_sub]
    exact (mul_le_of_le_one_left h2 hγ1).trans h1
  set w : Site l → ℝ := drawAt ω q with hw
  have hZ : (fun y => P1.1 y - P0.1 y) = fun y => Real.sqrt v * w y := by
    exact gridX_succ_sub g γ q hqn ω
  have hZn : ‖P1.1 - P0.1‖ ≤ v ^ (5 / 12 : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hv0.le _)).2 fun y => ?_
    have e : (P1.1 - P0.1) y = Real.sqrt v * w y := congrFun hZ y
    rw [e, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hdraw y) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
    norm_num
  have hτmesh : τ ≤ V ^ (-Ag) := hτ.2.trans hmesh
  have hnum := fourthPath_num (a := aρ) hV1 hC₁ hC₁V hA₁
    ((le_max_left _ _).trans ((le_max_right _ _).trans hAg))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hAg)) hτ0 hτmesh hv0 hvτ
    (norm_nonneg _) hZn
  have hball : ‖P1.1 - P0.1‖ + (P1.2 - P0.2) < 1 / C₁ * V ^ (-A₁) * ρ := hnum.1
  have hexpand := hexp l H0 E γ m.im V ρ δn κ P0 P1 ν hP.realSym hP.γ_pos hP.Y_pos
    (by
      rw [hγ_def, inv_eq_one_div]
      exact one_div_le_one_div_of_le h𝔪0 h𝔪V)
    (hγ1.trans hV1)
    ((inv_le_of_inv_le₀ hc₀ (h𝔪c.trans h𝔪V)).trans hYlo) (hYm.trans h𝔪V) hδmem.1.le
    hδmem.2 hκ0 le_rfl hP.beta_le hP.root hP.inv hP.cap hP.ρ_pos hP.ρ_le
    (by
      change gridTime g q ≤ gridTime g (q + 1)
      linarith) hball n' hn'max x
  dsimp only at hexpand
  set F := baseObsFn H0 E γ m.im ρ (fourthStep_obs δn n' κ) ν with hF
  have hF0 : F P0 x x = fourthStep_obs δn n' κ d x x := by
    have e : F P0 = fourthStep_obs δn n' κ (baseBranch H0 E γ m.im nu P0) := rfl
    rw [e, hbase]
  have hF1 : F P1 x x = fourthStep_obs δn n' κ d' x x := by
    have e : F P1 = fourthStep_obs δn n' κ
        (baseData H0 E γ m.im P1 ((baseStep H0 E γ ρ P1 ν).getD 0)) := rfl
    have e1 : baseStep H0 E γ ρ P1 ν = some ν' := hbs
    rw [e, e1, Option.getD_some, ← hd']
  have hgen : genM γ F P0 x x = gen γ X P0 := rfl
  have hPeq : fourthPath_P E 𝔪 𝔟 ρ m g ℰ k ω J p j₀ n' q x =
      (∑ y, ((P1.1 y - P0.1 y : ℝ) : ℂ) * comparisonStep_lin F P0 y x x).re := by
    have eF : ∀ Z, stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J
        (fun _ d => fourthPath_obs p 𝔪 m j₀ n' d) q Z = F (Z, gridTime g q) := by
      intro Z
      rw [stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k hk ω J q hJq hqJ (fourthPath_obs p 𝔪 m j₀ n') Z,
        hrun]
      rfl
    unfold fourthPath_P gridPrimitive
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : P1.1 y - P0.1 y = Real.sqrt v * w y := congrFun hZ y
    rw [e1, Matrix.smul_apply, smul_eq_mul, of_apply]
    have e2 : (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J
        (fun _ d => fourthPath_obs p 𝔪 m j₀ n' d) q Z x x) =
        fun Z => F (Z, P0.2) x x := by
      funext Z
      rw [eF Z]
    change ((Real.sqrt v : ℝ) : ℂ) * (((w y : ℝ) : ℂ) * fderiv ℝ (fun Z => stageObsFnE E 𝔪 𝔟 ρ
      m g ℰ k ω J (fun _ d => fourthPath_obs p 𝔪 m j₀ n' d) q Z x x) P0.1 (Pi.single y 1)) = _
    rw [e2, Complex.ofReal_mul, mul_assoc]
    rfl
  have hHeq : fourthPath_H E 𝔪 𝔟 ρ m g ℰ k ω J p j₀ n' q x =
      ((1 / 2 : ℂ) * ((fun y => ((P1.1 y - P0.1 y : ℝ) : ℂ)) ⬝ᵥ (comparisonStep_quad F P0 x x *ᵥ
          fun y => ((P1.1 y - P0.1 y : ℝ) : ℂ))) -
        (((remVar γ P0.2 - remVar γ P1.2) / 2 : ℝ) : ℂ) *
          (comparisonStep_quad F P0 x x).trace).re := by
    have eH : stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J
        (fun _ d => fourthPath_obs p 𝔪 m j₀ n' d) q) (gridX g γ q ω) x x =
        comparisonStep_quad F P0 x x := by
      have eF : (fun Z => stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J
          (fun _ d => fourthPath_obs p 𝔪 m j₀ n' d) q Z x x) = fun Z => F (Z, P0.2) x x := by
        funext Z
        rw [stageObsFnE_eq_run E 𝔪 𝔟 ρ m g ℰ k hk ω J q hJq hqJ (fourthPath_obs p 𝔪 m j₀ n') Z,
          hrun]
        rfl
      unfold stageHess comparisonStep_quad
      rw [eF]
    have edZ : (fun y => ((P1.1 y - P0.1 y : ℝ) : ℂ)) =
        ((Real.sqrt v : ℝ) : ℂ) • fun y => ((w y : ℝ) : ℂ) := by
      funext y
      have e1 : P1.1 y - P0.1 y = Real.sqrt v * w y := congrFun hZ y
      rw [e1, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have ev : remVar γ P0.2 - remVar γ P1.2 = v := hvdef.symm
    have hsq : ((Real.sqrt v : ℝ) : ℂ) * ((Real.sqrt v : ℝ) : ℂ) = (v : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0.le]
    unfold fourthPath_H
    dsimp only
    rw [← hγ_def, eH, edZ, ev, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc (((Real.sqrt v : ℝ) : ℂ)), hsq]
    push_cast
    congr 1
    ring
  have hrem : (fourthStep_obs δn n' κ d' x x).re ≤ (fourthStep_obs δn n' κ d x x).re +
      τ * ((gen γ X P0).re + 1) + fourthPath_P E 𝔪 𝔟 ρ m g ℰ k ω J p j₀ n' q x +
      fourthPath_H E 𝔪 𝔟 ρ m g ℰ k ω J p j₀ n' q x := by
    have h := (Complex.re_le_norm _).trans (hexpand.trans hnum.2)
    rw [hF0, hF1, hgen] at h
    simp only [Complex.sub_re] at h
    have eτ : P1.2 - P0.2 = τ := rfl
    rw [eτ, Complex.re_ofReal_mul] at h
    rw [hPeq, hHeq]
    simp only [Complex.sub_re]
    linarith
  have hXeq : ∀ e : RespData l, (fourthStep_obs δn n' κ e x x).re =
      fourthPath_X p 𝔪 m j₀ n' e x := fun e => rfl
  rw [hXeq, hXeq] at hrem
  have hG : fourthPath_Gmax p.J = 6 * (3 + Real.sqrt p.J + p.J) + 1 + 1 := by
    unfold fourthPath_Gmax
    ring
  refine ⟨?_, fun h100 hJ2 hV1x => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hG1 1) hτ0.le
    rw [hG]
    linarith
  · have hn0 : n' ≠ 0 := by omega
    have hδ4 : δn = fourth_delta p.Bs p.K₀ n' := by
      rw [hδn]
      simp [fourthTests_delta, hn0]
    have hTr : T = rowB4 𝔪 j₀ (gridTime g q) := by
      rw [hT]
      simp [fourthPath_level, hn0]
    have h := (hdrift1 l H0 E γ m.im 𝔟 p.Bs p.K₀ κ nu (stepTestBound_U V ρ P0) P0 n' x hBST hBs
      (by omega) hκ0 (by rw [hbase]; exact hJm) (by rw [hbase]; exact hNM)
      (by
        rw [hbase]
        intro z
        have h := (fourthPath_V_zero_le d z).trans hJ2
        simpa [fourthStep_V] using h)
      (by
        rw [hbase, hTd, hTr, ← hδ4]
        exact hV1x)).1
    rw [hbase, ← hδ4] at h
    change (gen γ X P0).re ≤ -(2 * (n' : ℝ)) * (fourthStep_V δn n' d x / (1 + κ * d.β)) + 15 +
      Cs2 * (colE d 2 b x (1 + κ * d.β) + colE d 2 b x (1 + κ * d.β) ^ 2 +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m)) at h
    rw [hTd] at h
    have h3 := herrall Cs2 hCs2.le (by linarith)
    have h4 : (gen γ X P0).re + 1 ≤ 17 - 2 * n' * fourthPath_X p 𝔪 m j₀ n' d x := by
      rw [hXd]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hτ0.le
    linarith

/-! ### The tests over a window -/

/-- The stage tests of §14.8 of Proposition 8 [wa:prop] under the stop: if the stop condition holds
at every node `k_J ≤ q < e`, `e ≤ k_{J+1}`, the draws of these steps are bounded and on every
window `[s, e)` the primitive terms sum to at most `𝔟^{−d/200}` and the second-order terms to at
most `(l²)^{−4}`. -/
theorem fourthPath_tests (p : FourthTests_Cst) (E 𝔪 𝔟 ρ CP C Δ Cp j₀ : ℝ) (m : ℂ) {n : ℕ}
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) (J : ℕ)
    (hT : ω ∈ fourthTests_T p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g k ℰ J) (e : ℕ) (he : k J ≤ e)
    (he1 : e ≤ k (J + 1))
    (hOK : ∀ q, k J ≤ q → q < e →
      fourthTests_stop p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g (oneCell ℰ) k ω q) :
    (∀ q, k J ≤ q → q < e → q < n → ∀ y,
      |drawAt ω q y| ≤ g.stepVarN (1 / 𝔪) q ^ (-(1 / 12 : ℝ))) ∧
    ∀ n' : ℕ, n' = 0 ∨ 100 ≤ n' ∧ n' ≤ p.lmax → ∀ (x : Site l) (s : ℕ), k J ≤ s → s ≤ e →
      ∑ q ∈ Finset.Ico s e, fourthPath_P E 𝔪 𝔟 ρ m g ℰ k ω J p j₀ n' q x ≤
          𝔟 ^ (-(dExp / 200)) ∧
        ∑ q ∈ Finset.Ico s e, fourthPath_H E 𝔪 𝔟 ρ m g ℰ k ω J p j₀ n' q x ≤
          ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) := by
  obtain ⟨hdraw, hprim, hchaos⟩ := hT
  set OK := fourthTests_stop p E 𝔪 𝔟 ρ CP C Δ Cp j₀ m g (oneCell ℰ) k ω with hOKdef
  have hb : e ≤ k J + stageStop OK k J := by
    rcases he.lt_or_eq with h | h
    · have h1 : e - k J - 1 < k (J + 1) - k J := by omega
      have h2 := (stepTestProb_lt_stop_iff OK k J h1).2
        fun r hr => hOK (k J + r) (by omega) (by omega)
      omega
    · omega
  refine ⟨fun q hq hqe hqn => hdraw q hq (lt_of_lt_of_le hqe hb) hqn, fun n' hn' x s hs1 hse => ?_⟩
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  set X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ :=
    fun _ d => fourthPath_obs p 𝔪 m j₀ n' d with hX
  have hmem : X ∈ fourthTests_list l p (fourthTests_kappa 𝔪 m.im j₀) := by
    refine List.mem_map.2 ⟨n', ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_insert, Finset.mem_Icc]
    exact hn'
  have hF : stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω J X = stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω J X := by
    rw [stageObsFn_eq_E, hcorr]
  constructor
  · have h := hprim X hmem s e hs1 hse hb
    rw [hF] at h
    have h1 := (Complex.re_le_norm _).trans ((rowNode_entry_le_opNorm _ x x).trans h)
    refine le_trans (le_of_eq ?_) h1
    unfold fourthPath_P gridPrimitive
    rw [Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
  · have h := hchaos X hmem s e hs1 hse hb x x
    rw [hF] at h
    have h1 := (Complex.re_le_norm _).trans h
    refine le_trans (le_of_eq ?_) h1
    rw [Complex.re_sum]
    rfl

end Anderson2D.Stage

end
