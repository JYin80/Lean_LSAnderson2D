module

public import Anderson2D.ShortPath.Restart
public import Anderson2D.ShortPath.Rank
public import Anderson2D.Stage.Producer
public import Anderson2D.Regrade.CentralPrim

/-!
# The primary run in the transition range

The transition run as a local run with causal pass events and the terminal bounds, §28.4.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder
open Anderson2D.Assign

noncomputable section

namespace Anderson2D.ShortPath

variable {l : ℕ} [NeZero l]

/-! ### The response matrices at a positive solution -/

/-- Cauchy–Schwarz for real sums over the sites. -/
private theorem run_cs (f g : Site l → ℝ) :
    ∑ a, f a * g a ≤ Real.sqrt (∑ a, f a ^ 2) * Real.sqrt (∑ a, g a ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The masses of a state with `K, β, y > 0` are positive. -/
private theorem run_mass (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (x : Site l) : 0 < d.mass x :=
  mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)

/-- Minkowski's inequality for a weighted sum of squares. -/
private theorem run_minkowski {ι : Type*} [Fintype ι] (p a b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∑ i, p i * (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i, p i * a i ^ 2) + Real.sqrt (∑ i, p i * b i ^ 2)) ^ 2 := by
  have ha : 0 ≤ ∑ i, p i * a i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hb : 0 ≤ ∑ i, p i * b i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have h1 : ∑ i, p i * (a i * b i) ≤
      Real.sqrt (∑ i, p i * a i ^ 2) * Real.sqrt (∑ i, p i * b i ^ 2) := by
    rw [← Real.sqrt_mul ha]
    refine Real.le_sqrt_of_sq_le ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (p i) * a i)
      (fun i => Real.sqrt (p i) * b i)
    simp only [mul_pow, Real.sq_sqrt (hp _)] at h
    refine (le_of_eq ?_).trans h
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-(a i * b i)) * Real.mul_self_sqrt (hp i)
  have h2 : ∑ i, p i * (a i + b i) ^ 2 =
      (∑ i, p i * a i ^ 2) + (2 * ∑ i, p i * (a i * b i)) + ∑ i, p i * b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

/-- `Σ_j|u(j)_x|² ≤ 2J₀/K` at a positive solution, for `‖(1 − Q)⁻¹‖ ≤ 4/3`. -/
private theorem run_u (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hsym : d.Cᵀ = d.C) (hdet : IsUnit (1 - d.Qd).det)
    (hdet' : IsUnit (1 - analyticQ d.G d.β).det)
    (hinv : OpNormLe (1 - analyticQ d.G d.β)⁻¹ (4 / 3)) (x : Site l) :
    ∑ j, ‖d.u j x‖ ^ 2 ≤ 2 * (d.J 0 / d.m) := by
  have hc := run_mass d hm hβ hy
  have hh : 0 < d.h := div_pos hβ hm
  have hyC : ∀ a, ((d.y a : ℝ) : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.2 (hy a).ne'
  have hGsym : ∀ a b, d.G b a = d.G a b := fun a b => by
    have h := congrFun (congrFun hsym a) b
    simp only [transpose_apply, RespData.C, of_apply] at h
    have h1 : (Real.sqrt (d.y a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy a)).ne'
    have h2 : (Real.sqrt (d.y b) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy b)).ne'
    have h3 : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
    have h4 : ((d.β : ℂ) * Real.sqrt (d.y a) * Real.sqrt (d.y b)) * d.G b a =
        ((d.β : ℂ) * Real.sqrt (d.y a) * Real.sqrt (d.y b)) * d.G a b := by
      linear_combination h
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h3 h1) h2) h4
  set Q := analyticQ d.G d.β with hQ
  set R := (1 - Q)⁻¹ with hR
  have hQs : Qᵀ = Q := by
    ext a b
    simp only [transpose_apply, hQ, analyticQ, of_apply, hGsym a b]
  have hRs : Rᵀ = R := by
    rw [hR, transpose_nonsing_inv, transpose_sub, transpose_one, hQs]
  have hRl : (1 - Q) * R = 1 := mul_nonsing_inv _ hdet'
  have hRr : R * (1 - Q) = 1 := nonsing_inv_mul _ hdet'
  have hcomm : R * Q = Q * R := by
    rw [Matrix.sub_mul, Matrix.one_mul] at hRl
    rw [Matrix.mul_sub, Matrix.mul_one] at hRr
    have h := hRr.trans hRl.symm
    exact sub_right_injective h
  -- `𝒮𝒬 = diag(1/y) (1 − Q)⁻¹Q diag(y)`
  set Dy : Matrix (Site l) (Site l) ℂ := diagonal fun a => ((d.y a : ℝ) : ℂ) with hDy
  set Di : Matrix (Site l) (Site l) ℂ := diagonal fun a => ((d.y a : ℝ) : ℂ)⁻¹ with hDi
  have hyi : Dy * Di = 1 := by
    rw [hDy, hDi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hyC a)
  have hQd : d.Qd = Di * Q * Dy := by
    ext a b
    rw [hDi, hDy, mul_diagonal, diagonal_mul]
    simp only [RespData.Qd, hQ, analyticQ, of_apply]
    push_cast
    ring
  have hSQ : d.S * d.Qd = Di * (R * Q) * Dy := by
    have h1 : (1 - d.Qd) * (Di * (R * Q) * Dy) = d.Qd := by
      calc (1 - d.Qd) * (Di * (R * Q) * Dy) =
          Di * (R * Q) * Dy - Di * (Q * (Dy * Di) * (R * Q)) * Dy := by
            rw [hQd, Matrix.sub_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = Di * ((1 - Q) * R * Q) * Dy := by
            rw [hyi, Matrix.mul_one, ← Matrix.sub_mul, ← Matrix.mul_sub]
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = d.Qd := by rw [hRl, Matrix.one_mul, hQd]
    calc d.S * d.Qd = d.S * ((1 - d.Qd) * (Di * (R * Q) * Dy)) := by rw [h1]
      _ = _ := by rw [← Matrix.mul_assoc, RespData.S, nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hent : ∀ j, d.u j x = -(((d.y x : ℝ) : ℂ)⁻¹ * (R *ᵥ fun t => Q t x) j *
      ((d.y j : ℝ) : ℂ) * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ)) := fun j => by
    have h1 : (R * Q) x j = (R *ᵥ fun t => Q t x) j := by
      have h2 : (R * Q) x j = (R * Q) j x := by
        have h3 : (R * Q)ᵀ = R * Q := by rw [transpose_mul, hQs, hRs, hcomm]
        exact (congrFun (congrFun h3 j) x)
      rw [h2]
      rfl
    have h4 : (Di * (R * Q) * Dy) x j =
        ((d.y x : ℝ) : ℂ)⁻¹ * (R * Q) x j * ((d.y j : ℝ) : ℂ) := by
      rw [hDi, hDy, mul_diagonal, diagonal_mul]
    simp only [RespData.u, Pi.neg_apply, mulVec, dotProduct, RespData.Zdir, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hSQ, h4, h1]
    rfl
  have hsq : ∀ j, ‖d.u j x‖ ^ 2 =
      (d.m * d.mass x)⁻¹ * ‖(R *ᵥ fun t => Q t x) j‖ ^ 2 := fun j => by
    have h0 : d.m * d.mass j = d.β * d.y j ^ 2 := by
      simp only [RespData.mass, RespData.h]; field_simp
    have h0' : d.m * d.mass x = d.β * d.y x ^ 2 := by
      simp only [RespData.mass, RespData.h]; field_simp
    have hj := hy j
    have hx := hy x
    have h1 : 0 < d.m * d.mass j := mul_pos hm (hc j)
    rw [hent, norm_neg, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, inv_pow, sq_abs, sq_abs, sq_abs, div_pow, Real.sq_sqrt h1.le,
      h0, h0']
    field_simp
  have hJ : ∑ t, ‖Q t x‖ ^ 2 ≤ d.mass x * d.J 0 := by
    have hle : ∑ b, d.mass b * d.rho x b ^ (2 * 0) * d.D x b ^ 2 ≤ d.J 0 :=
      le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
        (Set.finite_range _).bddAbove x
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle (hc x).le)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht := hy t
    have hx := hy x
    have h1 : ‖Q t x‖ = d.β * ‖d.G x t‖ ^ 2 := by
      simp only [hQ, analyticQ, of_apply, hGsym x t, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hβ]
    have h2 : ‖d.C x t‖ ^ 2 = d.β ^ 2 * d.y x * d.y t * ‖d.G x t‖ ^ 2 := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, Real.sq_sqrt hx.le, Real.sq_sqrt ht.le]
      ring
    rw [h1, RespData.D, h2, mul_zero, pow_zero]
    simp only [RespData.mass, RespData.h]
    field_simp
  simp only [hsq]
  rw [← Finset.mul_sum]
  have h1 := (hinv fun t => Q t x).trans (mul_le_mul_of_nonneg_left hJ (sq_nonneg _))
  have h2 : 0 ≤ d.J 0 := by
    have := (Finset.sum_nonneg fun t _ => sq_nonneg ‖Q t x‖).trans hJ
    exact nonneg_of_mul_nonneg_right this (hc x)
  have hcx := hc x
  calc _ ≤ (d.m * d.mass x)⁻¹ * ((4 / 3) ^ 2 * (d.mass x * d.J 0)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 16 / 9 * (d.J 0 / d.m) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg h2 hm.le)

/-- `|g_z| ≤ ‖B₁‖` at a positive solution: `(CB₁C)_zz` is the form of `B₁` at the column `Ce_z`, of
squared length `Kc_z`. -/
private theorem run_g (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : d.Cᵀ = d.C) (hrow : ∀ a, ∑ b, d.mass b * d.D a b = 1) {s : ℝ} (hs : 0 ≤ s)
    (hB : OpNormLe d.B s) (z : Site l) : ‖d.gd z‖ ≤ s := by
  have hCsym : ∀ x z, d.C z x = d.C x z := fun x z => congrFun (congrFun hsym x) z
  have hpos : 0 < d.m * d.mass z := mul_pos hm (hc z)
  set col : Site l → ℂ := fun y => d.C y z with hcol
  have e : (d.C * d.B * d.C) z z = ∑ y, d.C z y * (d.B *ᵥ col) y := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have hcol2 : ∑ y, ‖col y‖ ^ 2 = d.m * d.mass z := by
    rw [← mul_one (d.m * d.mass z), ← hrow z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := hc y
    have := hc z
    change ‖d.C y z‖ ^ 2 = _
    rw [RespData.D, hCsym z y]
    field_simp
  have h1 : ‖(d.C * d.B * d.C) z z‖ ≤ d.m * d.mass z * s := by
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    refine (run_cs _ _).trans ?_
    have h2 : ∑ y, ‖d.C z y‖ ^ 2 = d.m * d.mass z := by
      rw [← hcol2]
      exact Finset.sum_congr rfl fun y _ => congrArg (fun w => ‖w‖ ^ 2) (hCsym y z)
    have h3 := hB col
    rw [hcol2] at h3
    rw [h2]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)).trans
      (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]
    linear_combination s * Real.mul_self_sqrt hpos.le
  rw [RespData.gd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_le_iff₀ hpos]
  linarith

/-- `‖(1 − A)⁻¹‖ ≤ 4/3` for `‖A‖ ≤ 1/4`. -/
private theorem run_neumann {A : Matrix (Site l) (Site l) ℂ} (hA : OpNormLe A (1 / 4)) :
    IsUnit (1 - A).det ∧ OpNormLe (1 - A)⁻¹ (4 / 3) := by
  have key : ∀ v : Site l → ℂ, ∑ a, ‖v a‖ ^ 2 ≤ (4 / 3) ^ 2 * ∑ a, ‖((1 - A) *ᵥ v) a‖ ^ 2 :=
    fun v => by
      have h1 : ∑ a, ‖v a‖ ^ 2 ≤ ∑ a, 1 * (‖((1 - A) *ᵥ v) a‖ + ‖(A *ᵥ v) a‖) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [one_mul]
        refine pow_le_pow_left₀ (norm_nonneg _) (le_trans (le_of_eq ?_) (norm_add_le _ _)) 2
        rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_add_cancel]
      have h2 := h1.trans (run_minkowski (fun _ => 1) _ _ fun _ => zero_le_one)
      simp only [one_mul] at h2
      have hV : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have hU : 0 ≤ ∑ a, ‖((1 - A) *ᵥ v) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have h3 : Real.sqrt (∑ a, ‖(A *ᵥ v) a‖ ^ 2) ≤ 1 / 4 * Real.sqrt (∑ a, ‖v a‖ ^ 2) := by
        refine (Real.sqrt_le_sqrt (hA v)).trans (le_of_eq ?_)
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      have h4 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by positivity)] at h4
      have h5 : Real.sqrt (∑ a, ‖v a‖ ^ 2) ≤
          4 / 3 * Real.sqrt (∑ a, ‖((1 - A) *ᵥ v) a‖ ^ 2) := by linarith
      have h6 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
      rwa [mul_pow, Real.sq_sqrt hV, Real.sq_sqrt hU] at h6
  have hdet : IsUnit (1 - A).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := key v
    rw [hv] at h1
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at h1
    apply hv0
    funext a
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖v b‖).1
      (le_antisymm h1 (Finset.sum_nonneg fun b _ => sq_nonneg _)) a (Finset.mem_univ a)
    simpa using this
  refine ⟨hdet, fun x => ?_⟩
  have h := key ((1 - A)⁻¹ *ᵥ x)
  rwa [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h

/-- An operator bound can be raised. -/
private theorem run_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-! ### The sup norm of `(I − 𝒬)⁻¹`

`‖v‖_∞` of (13.9) [cl:basic] with a constant independent of the side of the torus, from the tail of
`𝒫` in the first line of (14.3) [wa:spatial]. -/

/-- The entries of the powers of a complex matrix are dominated by the powers of the matrix of the
norms. -/
private theorem run_pow_norm (A : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) (n : ℕ)
    (x : Site l) :
    ‖((A ^ n) *ᵥ v) x‖ ≤ (((Matrix.of fun a b => ‖A a b‖) ^ n) *ᵥ fun z => ‖v z‖) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ih z) (norm_nonneg _)

/-- The powers of a nonnegative matrix are nonnegative. -/
private theorem run_pow_nonneg (P : Matrix (Site l) (Site l) ℝ) (h0 : ∀ a b, 0 ≤ P a b) (n : ℕ) :
    ∀ a b, 0 ≤ (P ^ n) a b := by
  induction n with
  | zero =>
    intro a b
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    intro a b
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (h0 _ _) (ih _ _)

/-- The powers of a substochastic matrix are substochastic. -/
private theorem run_pow_row (P : Matrix (Site l) (Site l) ℝ) (h0 : ∀ a b, 0 ≤ P a b)
    (h1 : ∀ a, ∑ b, P a b ≤ 1) (n : ℕ) (a : Site l) : ∑ b, (P ^ n) a b ≤ 1 := by
  induction n generalizing a with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ z, ∑ b, P a z * (P ^ n) z b = ∑ z, P a z * ∑ b, (P ^ n) z b := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ z, P a z * 1 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih z) (h0 _ _)
      _ ≤ 1 := by simpa using h1 a

/-- A path of `n` steps that leaves the ball of radius `nt` has a step longer than `t`: the tail of
`P^n` is at most `n` times the tail of `P`. -/
private theorem run_pow_tail (P : Matrix (Site l) (Site l) ℝ) (h0 : ∀ a b, 0 ≤ P a b)
    (h1 : ∀ a, ∑ b, P a b ≤ 1) {t τ : ℝ}
    (hτ : ∀ a, ∑ b with t < (torusDist a b : ℝ), P a b ≤ τ) (n : ℕ) (x : Site l) :
    ∑ z with (n : ℝ) * t < (torusDist x z : ℝ), (P ^ n) x z ≤ n * τ := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun z hz => ?_)
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl
    simp [torusDist, cyclicDist] at hz
  | succ n ih =>
    have hτ0 : 0 ≤ τ := (Finset.sum_nonneg fun b _ => h0 x b).trans (hτ x)
    have hpow := run_pow_nonneg P h0 n
    have hF : ∀ y, ∑ z with ((n + 1 : ℕ) : ℝ) * t < (torusDist x z : ℝ), (P ^ n) y z ≤
        (if t < (torusDist x y : ℝ) then 1 else 0) + n * τ := by
      intro y
      split_ifs with h
      · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hτ0))
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun z _ _ => hpow y z).trans (run_pow_row P h0 h1 n y)
      · rw [zero_add]
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
          fun z _ _ => hpow y z) (ih y)
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨Finset.mem_univ z, ?_⟩
        have h2 : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
          exact_mod_cast transferSquares_torusDist_triangle x y z
        have h3 := not_lt.1 h
        have h4 := hz.2
        push_cast at h4
        linarith
    calc ∑ z with ((n + 1 : ℕ) : ℝ) * t < (torusDist x z : ℝ), (P ^ (n + 1)) x z
        = ∑ y, P x y * ∑ z with ((n + 1 : ℕ) : ℝ) * t < (torusDist x z : ℝ), (P ^ n) y z := by
          simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ y, P x y * ((if t < (torusDist x y : ℝ) then 1 else 0) + n * τ) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hF y) (h0 _ _)
      _ = (∑ y with t < (torusDist x y : ℝ), P x y) + (∑ y, P x y) * (n * τ) := by
          rw [Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_add, mul_ite, mul_one, mul_zero]
      _ ≤ τ + 1 * (n * τ) := add_le_add (hτ x)
          (mul_le_mul_of_nonneg_right (h1 x) (mul_nonneg (Nat.cast_nonneg n) hτ0))
      _ = ((n + 1 : ℕ) : ℝ) * τ := by push_cast; ring

/-- A contraction of a weighted square norm iterates. -/
private theorem run_l2 {c : Site l → ℝ} {A : Matrix (Site l) (Site l) ℂ} {q : ℝ}
    (h : ∀ f : Site l → ℂ, ∑ a, c a * ‖(A *ᵥ f) a‖ ^ 2 ≤ q ^ 2 * ∑ a, c a * ‖f a‖ ^ 2) (n : ℕ)
    (f : Site l → ℂ) :
    ∑ a, c a * ‖((A ^ n) *ᵥ f) a‖ ^ 2 ≤ (q ^ n) ^ 2 * ∑ a, c a * ‖f a‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    refine (h _).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (sq_nonneg q)).trans (le_of_eq ?_)
    rw [pow_succ']
    ring

/-- A torus ball of radius `T` has at most `(2T + 1)²` sites. -/
private theorem run_card_ball (x : Site l) (T : ℕ) :
    (Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card ≤ (2 * T + 1) ^ 2 := by
  have h1 : ∀ a b : ZMod l, cyclicDist a b ≤ T →
      ∃ n ∈ Finset.Icc (-(T : ℤ)) T, a + (n : ZMod l) = b := by
    intro a b h
    unfold cyclicDist at h
    rcases min_le_iff.1 h with h | h
    · refine ⟨-((a - b).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨((b - a).val : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  have hsub : (Finset.univ.filter fun z : Site l => torusDist x z ≤ T) ⊆
      (Finset.Icc (-(T : ℤ)) T ×ˢ Finset.Icc (-(T : ℤ)) T).image
        (fun p => (x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l))) := by
    intro z hz
    have hz' : torusDist x z ≤ T := (Finset.mem_filter.1 hz).2
    unfold torusDist at hz'
    obtain ⟨a, ha, ha'⟩ := h1 x.1 z.1 (le_of_max_le_left hz')
    obtain ⟨b, hb, hb'⟩ := h1 x.2 z.2 (le_of_max_le_right hz')
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, Prod.ext ha' hb'⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, Int.card_Icc, sq,
    show ((T : ℤ) + 1 - -(T : ℤ)).toNat = 2 * T + 1 by omega]

/-- The tail of `Σ n2^{−n}` beyond `a`. -/
private theorem run_geom (a N : ℕ) :
    ∑ n ∈ Finset.Ico (a + 1) N, (n : ℝ) * (1 / 2) ^ n ≤ (a + 2) * (1 / 2) ^ a := by
  rcases le_or_gt N (a + 1) with h | h
  · rw [Finset.Ico_eq_empty (not_lt.2 h), Finset.sum_empty]
    positivity
  have e : ∀ N, a + 1 ≤ N → ∑ n ∈ Finset.Ico (a + 1) N, (n : ℝ) * (1 / 2) ^ n =
      (a + 2) * (1 / 2) ^ a - (N + 1) * 2 * (1 / 2) ^ N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      rw [Finset.Ico_self, Finset.sum_empty, pow_succ]
      push_cast
      ring
    | succ N hN ih =>
      rw [Finset.sum_Ico_succ_top hN, ih, pow_succ]
      push_cast
      ring
  rw [e N h.le]
  have : (0 : ℝ) ≤ (N + 1) * 2 * (1 / 2) ^ N := by positivity
  linarith

/-- The solution of `u = f + Au` in sup norm, for `A` substochastic in norms, a contraction by `1/4`
in a weighted square norm with weights of ratio at most `9`, and tails of its rows of size `2^{−n}`
beyond `2^n r₀`. The bound `(n₀ + 2)‖f‖_∞` does not involve the side of the torus. -/
private theorem run_sup (A : Matrix (Site l) (Site l) ℂ) (c : Site l → ℝ) (hc : ∀ x, 0 < c x)
    (hratio : ∀ x z, c z ≤ 9 * c x) (hrow : ∀ x, ∑ z, ‖A x z‖ ≤ 1)
    (hL2 : ∀ f : Site l → ℂ,
      ∑ a, c a * ‖(A *ᵥ f) a‖ ^ 2 ≤ (1 / 4) ^ 2 * ∑ a, c a * ‖f a‖ ^ 2)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (h8 : 8 * ((n₀ : ℝ) + 2) ≤ r₀)
    (h2 : r₀ ^ 2 ≤ 2 ^ n₀)
    (htail : ∀ n : ℕ, n₀ < n → ∀ x,
      ∑ z with 2 ^ n * r₀ < (torusDist x z : ℝ), ‖A x z‖ ≤ (1 / 2) ^ n)
    (u f : Site l → ℂ) (hu : u = f + A *ᵥ u) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (x : Site l) :
    ‖u x‖ ≤ (n₀ + 2) * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf x)
  set P : Matrix (Site l) (Site l) ℝ := Matrix.of fun a b => ‖A a b‖ with hP
  have hP0 : ∀ a b, 0 ≤ P a b := fun a b => by rw [hP, of_apply]; exact norm_nonneg _
  have hP1 : ∀ a, ∑ b, P a b ≤ 1 := fun a => by simpa only [hP, of_apply] using hrow a
  have hit : ∀ N, u = (∑ n ∈ Finset.range N, (A ^ n) *ᵥ f) + (A ^ N) *ᵥ u := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have e : (A ^ N) *ᵥ u = (A ^ N) *ᵥ f + (A ^ (N + 1)) *ᵥ u := by
        conv_lhs => rw [hu]
        rw [mulVec_add, pow_succ, ← mulVec_mulVec]
      rw [Finset.sum_range_succ, add_assoc, ← e]
      exact ih
  -- the powers in sup norm
  have hsup : ∀ n, ‖((A ^ n) *ᵥ f) x‖ ≤ B := fun n => by
    refine (run_pow_norm A f n x).trans ?_
    calc ((P ^ n) *ᵥ fun z => ‖f z‖) x ≤ ∑ z, (P ^ n) x z * B :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf z) (run_pow_nonneg P hP0 n x z)
      _ ≤ 1 * B := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (run_pow_row P hP0 hP1 n x) hB
      _ = B := one_mul B
  -- the square norm at one site
  have hpt : ∀ (n : ℕ) (g : Site l → ℂ),
      c x * ‖((A ^ n) *ᵥ g) x‖ ^ 2 ≤ ((1 / 4) ^ n) ^ 2 * ∑ a, c a * ‖g a‖ ^ 2 := fun n g =>
    (Finset.single_le_sum (f := fun a => c a * ‖((A ^ n) *ᵥ g) a‖ ^ 2)
      (fun a _ => mul_nonneg (hc a).le (sq_nonneg _)) (Finset.mem_univ x)).trans (run_l2 hL2 n g)
  -- the powers beyond `n₀`
  have hlarge : ∀ n, n₀ < n → ‖((A ^ n) *ᵥ f) x‖ ≤ B * (6 * r₀ + 2) * (n * (1 / 2) ^ n) := by
    intro n hn
    set R : ℝ := (n : ℝ) * (2 ^ n * r₀) with hR
    have hR0 : 0 ≤ R := by positivity
    set g : Site l → ℂ := fun z => if (torusDist x z : ℝ) ≤ R then f z else 0 with hg
    set g' : Site l → ℂ := fun z => if (torusDist x z : ℝ) ≤ R then 0 else f z with hg'
    have hfg : f = g + g' := by
      funext z
      simp only [hg, hg', Pi.add_apply]
      split_ifs <;> simp
    -- the near part
    have hnear : ‖((A ^ n) *ᵥ g) x‖ ≤ (1 / 4) ^ n * B * 3 * (2 * R + 1) := by
      set T := ⌊R⌋₊ with hT
      have hsum : ∑ a, c a * ‖g a‖ ^ 2 ≤ 9 * c x * B ^ 2 * (2 * R + 1) ^ 2 := by
        have h1 : ∀ a, c a * ‖g a‖ ^ 2 ≤ if torusDist x a ≤ T then 9 * c x * B ^ 2 else 0 := by
          intro a
          by_cases h : (torusDist x a : ℝ) ≤ R
          · rw [ite_eq_left (Nat.le_floor h : torusDist x a ≤ T)]
            simp only [hg, ite_eq_left h]
            exact mul_le_mul (hratio x a) (pow_le_pow_left₀ (norm_nonneg _) (hf a) 2) (sq_nonneg _)
              (mul_nonneg (by norm_num) (hc x).le)
          · simp only [hg, ite_eq_right h, norm_zero]
            have : 0 ≤ 9 * c x * B ^ 2 :=
              mul_nonneg (mul_nonneg (by norm_num) (hc x).le) (sq_nonneg _)
            split_ifs <;> simp [this]
        refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h2 : ((Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card : ℝ) ≤
            (2 * R + 1) ^ 2 := by
          have h3 : ((Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card : ℝ) ≤
              (2 * (T : ℝ) + 1) ^ 2 := by exact_mod_cast run_card_ball x T
          have h4 : (T : ℝ) ≤ R := Nat.floor_le hR0
          exact h3.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        refine (mul_le_mul_of_nonneg_right h2 (mul_nonneg (mul_nonneg (by norm_num) (hc x).le)
          (sq_nonneg _))).trans (le_of_eq (by ring))
      have h5 := (hpt n g).trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
      have h6 : ‖((A ^ n) *ᵥ g) x‖ ^ 2 ≤ ((1 / 4) ^ n * B * 3 * (2 * R + 1)) ^ 2 := by
        refine le_of_mul_le_mul_left (h5.trans (le_of_eq ?_)) (hc x)
        ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h6
    -- the far part
    have hfar : ‖((A ^ n) *ᵥ g') x‖ ≤ B * (n * (1 / 2) ^ n) := by
      refine (run_pow_norm A g' n x).trans ?_
      have h1 : ((P ^ n) *ᵥ fun z => ‖g' z‖) x ≤
          ∑ z with (n : ℝ) * (2 ^ n * r₀) < (torusDist x z : ℝ), (P ^ n) x z * B := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases h : (torusDist x z : ℝ) ≤ R
        · rw [ite_eq_right (not_lt.2 h)]
          simp [hg', ite_eq_left h]
        · rw [ite_eq_left (not_le.1 h : R < torusDist x z)]
          simp only [hg', ite_eq_right h]
          exact mul_le_mul_of_nonneg_left (hf z) (run_pow_nonneg P hP0 n x z)
      refine h1.trans ?_
      rw [← Finset.sum_mul, mul_comm B]
      refine mul_le_mul_of_nonneg_right ?_ hB
      exact run_pow_tail P hP0 hP1 (fun a => by simpa only [hP, of_apply] using htail n hn a) n x
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have h4 : ((1 : ℝ) / 4) ^ n = (1 / 2) ^ n * (1 / 2) ^ n := by
      rw [← mul_pow]
      norm_num
    have h5 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    have h6 : ((1 : ℝ) / 2) ^ n ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (show 1 ≤ n by omega)
    have h7 : (1 / 4 : ℝ) ^ n * 3 * (2 * R + 1) ≤ (6 * r₀ + 1) * (n * (1 / 2) ^ n) := by
      have e : (1 / 4 : ℝ) ^ n * 3 * (2 * R + 1) =
          6 * r₀ * (n * (1 / 2) ^ n) + 3 * (1 / 2) ^ n * (1 / 2) ^ n := by
        rw [h4, hR]
        linear_combination (6 * (n : ℝ) * r₀ * (1 / 2) ^ n) * h5
      rw [e]
      have h8 : 3 * (1 / 2 : ℝ) ^ n * (1 / 2) ^ n ≤ n * (1 / 2) ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h9 := mul_le_mul_of_nonneg_left h7 hB
    have e : (A ^ n) *ᵥ f = (A ^ n) *ᵥ g + (A ^ n) *ᵥ g' := by rw [← mulVec_add, ← hfg]
    rw [e, Pi.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add hnear hfar).trans ?_)
    linear_combination h9
  -- the square norm of the remainder
  set K : ℝ := Real.sqrt ((∑ a, c a * ‖u a‖ ^ 2) / c x) with hK
  have hrem : ∀ N, ‖((A ^ N) *ᵥ u) x‖ ≤ (1 / 4) ^ N * K := by
    intro N
    have hS : 0 ≤ (∑ a, c a * ‖u a‖ ^ 2) / c x :=
      div_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)) (hc x).le
    have h1 : ‖((A ^ N) *ᵥ u) x‖ ^ 2 ≤ ((1 / 4) ^ N * K) ^ 2 := by
      rw [mul_pow, hK, Real.sq_sqrt hS, mul_div_assoc', le_div_iff₀ (hc x), mul_comm]
      exact hpt N u
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  have hbound : ∀ N, n₀ + 1 ≤ N → ‖u x‖ ≤ (n₀ + 2) * B + (1 / 4) ^ N * K := by
    intro N hN
    have h1 : ‖u x‖ ≤ (∑ n ∈ Finset.range N, ‖((A ^ n) *ᵥ f) x‖) + ‖((A ^ N) *ᵥ u) x‖ := by
      conv_lhs => rw [hit N]
      rw [Pi.add_apply, Finset.sum_apply]
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    have h3 : ∑ n ∈ Finset.range (n₀ + 1), ‖((A ^ n) *ᵥ f) x‖ ≤ (n₀ + 1) * B := by
      refine (Finset.sum_le_sum fun n _ => hsup n).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have h4 : ∑ n ∈ Finset.Ico (n₀ + 1) N, ‖((A ^ n) *ᵥ f) x‖ ≤ B := by
      have h5 : ∑ n ∈ Finset.Ico (n₀ + 1) N, ‖((A ^ n) *ᵥ f) x‖ ≤
          B * (6 * r₀ + 2) * ((n₀ + 2) * (1 / 2) ^ n₀) := by
        refine (Finset.sum_le_sum fun n hn => hlarge n (by
          have := (Finset.mem_Ico.1 hn).1
          omega)).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (run_geom n₀ N) (by positivity)
      have h6 : (6 * r₀ + 2) * ((n₀ + 2) * (1 / 2 : ℝ) ^ n₀) ≤ 1 := by
        have e : (1 / 2 : ℝ) ^ n₀ = (2 ^ n₀)⁻¹ := by rw [one_div, inv_pow]
        rw [e, ← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]
        refine le_trans ?_ h2
        have h7 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
        nlinarith
      refine h5.trans ?_
      rw [mul_assoc]
      exact mul_le_of_le_one_right hB h6
    rw [← Finset.sum_range_add_sum_Ico _ hN] at h1
    have h8 := hrem N
    linarith
  have hlim : Filter.Tendsto (fun N : ℕ => (n₀ + 2) * B + (1 / 4 : ℝ) ^ N * K) Filter.atTop
      (nhds ((n₀ + 2) * B + 0 * K)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).mul_const K)
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨n₀ + 1, hbound⟩)

/-! ### The rows (13.9) [cl:basic] with constants independent of the torus -/

/-- The determinant and inverse of `I − Q` and the rows of `u`, `g`, `B` of (13.9) [cl:basic] at a
positive solution with `‖Q‖ ≤ 1/4`. -/
private theorem run_basic (d : RespData l) (hd : RootState d)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 4)) :
    IsUnit (1 - analyticQ d.G d.β).det ∧ OpNormLe (1 - analyticQ d.G d.β)⁻¹ (4 / 3) ∧
    (∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ 2 * (d.J 0 / d.m)) ∧
    (∀ x, ‖d.gd x‖ ≤ 4 * Real.sqrt (d.J 0 / d.m)) ∧
    OpNormLe d.B (4 * Real.sqrt (d.J 0 / d.m)) := by
  have hd' := hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd'
  have hy : ∀ x, 0 < d.y x := fun x => hν.2.2 x
  have hc := run_mass d hm hβ hy
  obtain ⟨hsym, -, -, -, -, hrow, -, -, hdetQ, -⟩ :=
    resp_markov hH.1 hH.2 d hm hβ hν hG (q := 1 / 4) ⟨by norm_num, by norm_num⟩ hQ
  obtain ⟨-, -, hB4⟩ := resp_drift hH.1 hH.2 (q := 1 / 4) (J := d.J 0) d hm hβ hν hG
    ⟨by norm_num, by norm_num⟩ hQ le_rfl
  have h4 : (2 + 1 / 4 : ℝ) / (1 - 1 / 4) ^ 2 = 4 := by norm_num
  rw [h4] at hB4
  obtain ⟨hdet, hinv⟩ := run_neumann hQ
  exact ⟨hdet, hinv, fun x => run_u d hm hβ hy hsym hdetQ hdet hinv x,
    fun x => run_g d hm hc hsym hrow (by positivity) hB4 x, hB4⟩

/-- `‖v‖_∞ ≤ 400(1 + log 𝔪)√(J₀/K)`, the line of `v` of (13.9) [cl:basic], at a positive solution
with `1/2 ≤ y ≤ 3/2`, `‖Q‖ ≤ 1/4` and the first line of (14.3) [wa:spatial], for scales `h`
between `𝔪^{−63}` and `𝔪^{−1}`. The constant does not involve the side of the torus. -/
private theorem run_v (d : RespData l) (hd : RootState d)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 4)) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2)
    {Fam : Set (Site l → ℝ)} {aS bS R C 𝔪 : ℝ} (hS : SpatialFirst d Fam aS bS R C) (haS : 0 < aS)
    (hbS : 0 < bS) (h𝔪 : 1 ≤ 𝔪) (hL1 : 1 ≤ Real.log 𝔪)
    (hsq : 800 * Real.log 𝔪 ≤ 𝔪 ^ (1 / 2 : ℝ))
    (hll : 2 / bS * Real.log (Real.log 𝔪) ≤ Real.log 𝔪 / 10)
    (hab : 1 ≤ aS * bS * Real.log 𝔪 ^ 2) (hC : C ≤ Real.exp (aS * Real.log 𝔪 ^ 2 / 2))
    (hh1 : d.h ≤ 𝔪⁻¹) (hh2 : (𝔪 ^ 63)⁻¹ ≤ d.h) (hR1 : 1 ≤ R) (hR2 : Real.log R ≤ Real.log 𝔪 / 10)
    (x : Site l) : ‖d.v x‖ ≤ 400 * (1 + Real.log 𝔪) * Real.sqrt (d.J 0 / d.m) := by
  obtain ⟨-, -, -, hg, -⟩ := run_basic d hd hQ
  obtain ⟨-, hProw, -, hnorm, hmass, -⟩ := field_markov d hd
  have hd' := hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd'
  obtain ⟨-, -, -, -, -, -, -, -, hdetQ, hcontr⟩ :=
    resp_markov hH.1 hH.2 d hm hβ hν hG (q := 1 / 4) ⟨by norm_num, by norm_num⟩ hQ
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hh : 0 < d.h := div_pos hβ hm
  set L := Real.log 𝔪 with hL
  have hL0 : 0 < L := by linarith
  set r₀ : ℝ := R * L ^ (2 / bS) / Real.sqrt d.h with hr₀
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  have hR0 : 0 < R := by linarith
  have hLp : 0 < L ^ (2 / bS) := Real.rpow_pos_of_pos hL0 _
  have hr0 : 0 < r₀ := div_pos (mul_pos hR0 hLp) hsh
  -- the size of `r₀`
  have hrlow : 𝔪 ^ (1 / 2 : ℝ) ≤ r₀ := by
    have h1 : 1 ≤ L ^ (2 / bS) := Real.one_le_rpow hL1 (div_nonneg two_pos.le hbS.le)
    have h2 : Real.sqrt d.h ≤ (𝔪 ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt hh1
    rw [hr₀, le_div_iff₀ hsh]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h𝔪0.le (1 / 2))
    rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos h𝔪0 _).ne'] at h3
    exact h3.trans (by nlinarith)
  have hlr : Real.log r₀ ≤ 32 * L := by
    have h1 : Real.log r₀ = Real.log R + 2 / bS * Real.log L - Real.log d.h / 2 := by
      rw [hr₀, Real.log_div (mul_pos hR0 hLp).ne' hsh.ne', Real.log_mul hR0.ne' hLp.ne',
        Real.log_rpow hL0, Real.log_sqrt hh.le]
    have h2 : -(63 * L) ≤ Real.log d.h := by
      have h3 := Real.log_le_log (by positivity) hh2
      rw [Real.log_inv, Real.log_pow] at h3
      simpa [hL] using h3
    rw [h1]
    linarith
  have hr800 : 800 * L ≤ r₀ := hsq.trans hrlow
  have hlr0 : 0 < Real.log r₀ := Real.log_pos (by nlinarith)
  -- the number of steps
  set n₀ : ℕ := ⌈2 * Real.log r₀ / Real.log 2⌉₊ with hn₀
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq0 : 0 < 2 * Real.log r₀ / Real.log 2 := by positivity
  have hn1 : 1 ≤ n₀ := Nat.ceil_pos.2 hq0
  have hnle : (n₀ : ℝ) ≤ 93 * L + 1 := by
    have h1 := Nat.ceil_lt_add_one hq0.le
    have h2 : 2 * Real.log r₀ / Real.log 2 ≤ 93 * L := by
      rw [div_le_iff₀ hl2]
      have h3 := Real.log_two_gt_d9
      nlinarith
    rw [← hn₀] at h1
    linarith
  have h8 : 8 * ((n₀ : ℝ) + 2) ≤ r₀ := le_trans (by linarith) hr800
  have h2n : r₀ ^ 2 ≤ 2 ^ n₀ := by
    have h1 : 2 * Real.log r₀ ≤ n₀ * Real.log 2 := by
      have h2 := Nat.le_ceil (2 * Real.log r₀ / Real.log 2)
      rwa [← hn₀, div_le_iff₀ hl2] at h2
    have h3 : Real.log (r₀ ^ 2) ≤ Real.log (2 ^ n₀) := by
      rw [Real.log_pow, Real.log_pow]
      exact_mod_cast h1
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 h3
  -- the tails of the rows
  have htail : ∀ n : ℕ, n₀ < n → ∀ x,
      ∑ z with 2 ^ n * r₀ < (torusDist x z : ℝ), ‖d.Qd x z‖ ≤ (1 / 2) ^ n := by
    intro n _ y
    set Q₀ : ℝ := (2 : ℝ) ^ ((n : ℝ) * bS) * L ^ 2 with hQ₀
    have hfar : ∀ z, 2 ^ n * r₀ < (torusDist y z : ℝ) →
        Real.exp (aS * Q₀) ≤ Real.exp (aS * rDist d R y z ^ bS) := by
      intro z hz
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ haS.le)
      have h1 : (2 : ℝ) ^ n * L ^ (2 / bS) ≤ rDist d R y z := by
        unfold rDist RespData.rho
        rw [le_div_iff₀ hR0]
        have h2 := mul_le_mul_of_nonneg_right hz.le hsh.le
        refine le_trans (le_of_eq ?_) h2
        rw [hr₀]
        field_simp
      have h3 := Real.rpow_le_rpow (by positivity) h1 hbS.le
      refine le_trans (le_of_eq ?_) h3
      rw [Real.mul_rpow (by positivity) hLp.le, ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul hL0.le, div_mul_cancel₀ (2 : ℝ) hbS.ne',
        Real.rpow_two]
    have h1 : Real.exp (aS * Q₀) * ∑ z with 2 ^ n * r₀ < (torusDist y z : ℝ), ‖d.Qd y z‖ ≤ C := by
      rw [Finset.mul_sum]
      refine le_trans ?_ (hS.1 y)
      refine le_trans (Finset.sum_le_sum fun z hz => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun z => 2 ^ n * r₀ < (torusDist y z : ℝ)) Finset.univ)
          fun z _ _ => ?_)
      · rw [hnorm]
        exact mul_le_mul_of_nonneg_right (hfar z (Finset.mem_filter.1 hz).2)
          (by rw [← hnorm]; exact norm_nonneg _)
      · exact mul_nonneg (Real.exp_pos _).le (by rw [← hnorm]; exact norm_nonneg _)
    have h2 : C ≤ Real.exp (aS * Q₀) * (1 / 2) ^ n := by
      have h3 : 1 + (n : ℝ) * bS * Real.log 2 ≤ (2 : ℝ) ^ ((n : ℝ) * bS) := by
        rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2), add_comm]
        exact Real.add_one_le_exp _
      have h4 : ((1 : ℝ) / 2) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
      rw [h4, ← Real.exp_add]
      refine hC.trans (Real.exp_le_exp.2 ?_)
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg haS.le (sq_nonneg L))
      have h6 := mul_le_mul_of_nonneg_left hab (mul_nonneg (Nat.cast_nonneg n) hl2.le)
      have h7 : 0 ≤ aS * L ^ 2 := mul_nonneg haS.le (sq_nonneg L)
      rw [hQ₀]
      nlinarith
    exact le_of_mul_le_mul_left (h1.trans h2) (Real.exp_pos _)
  -- the masses
  have hratio : ∀ a b, d.mass b ≤ 9 * d.mass a := by
    intro a b
    have h1 : d.y b ^ 2 ≤ 9 * d.y a ^ 2 := by
      have h2 := hy a
      have h3 := hy b
      nlinarith
    calc d.mass b = d.h * d.y b ^ 2 := rfl
      _ ≤ d.h * (9 * d.y a ^ 2) := mul_le_mul_of_nonneg_left h1 hh.le
      _ = 9 * d.mass a := by unfold RespData.mass; ring
  have hv : d.v = d.gd + d.Qd *ᵥ d.v := by
    have h1 : (1 - d.Qd) *ᵥ d.v = d.gd := by
      unfold RespData.v RespData.S
      rw [mulVec_mulVec, mul_nonsing_inv _ hdetQ, one_mulVec]
    rw [sub_mulVec, one_mulVec] at h1
    rw [← h1, sub_add_cancel]
  have hrow : ∀ a, ∑ b, ‖d.Qd a b‖ ≤ 1 := fun a => by
    simp only [hnorm]
    exact (hProw a).le
  have h := run_sup d.Qd d.mass hmass hratio hrow hcontr hr0 hn1 h8 h2n htail d.v d.gd hv hg x
  refine h.trans ?_
  have hs := Real.sqrt_nonneg (d.J 0 / d.m)
  have h9 : ((n₀ : ℝ) + 2) * 4 ≤ 400 * (1 + L) := by linarith
  calc ((n₀ : ℝ) + 2) * (4 * Real.sqrt (d.J 0 / d.m))
      = ((n₀ : ℝ) + 2) * 4 * Real.sqrt (d.J 0 / d.m) := by ring
    _ ≤ 400 * (1 + L) * Real.sqrt (d.J 0 / d.m) := mul_le_mul_of_nonneg_right h9 hs

/-- (21.4) [tr:inputs] with the constants `C_I = 4/3` and `C_b = 400`: the lines of `TrInputs` with
these constants from the lines with any constants, `‖Q‖ ≤ 1/4` and the bound of `v`. -/
private theorem run_inputs {d : RespData l} {𝔪 𝔟 CP CI Cb ϑ : ℝ} (h : TrInputs d 𝔪 𝔟 CP CI Cb ϑ)
    (hd : RootState d) (hQ : OpNormLe (analyticQ d.G d.β) (1 / 4))
    (hv : ∀ x, ‖d.v x‖ ≤ 400 * (1 + Real.log 𝔪) * Real.sqrt (d.J 0 / d.m)) :
    TrInputs d 𝔪 𝔟 CP (4 / 3) 400 ϑ := by
  obtain ⟨hdet, hinv, hu, hg, hB⟩ := run_basic d hd hQ
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, -, -, -, -, -, -⟩ := h
  have hs := Real.sqrt_nonneg (d.J 0 / d.m)
  have hJ : 0 ≤ d.J 0 / d.m := by
    have h1 := hu 0
    have h2 : 0 ≤ ∑ j, ‖d.u j 0‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have h4 : 4 * Real.sqrt (d.J 0 / d.m) ≤ 400 * Real.sqrt (d.J 0 / d.m) :=
    mul_le_mul_of_nonneg_right (by norm_num) hs
  exact ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, hdet, hinv,
    fun x => (hu x).trans (mul_le_mul_of_nonneg_right (by norm_num) hJ),
    fun x => (hg x).trans h4, run_op_mono (by positivity) h4 hB, hv⟩

/-! ### The metrics of the incoming states -/

section Met

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f(A) = U diag(f(λ)) Uᵀ` for a real symmetric `A` with orthonormal eigenvectors `U`. -/
private theorem run_cfc_eq_mul_diagonal_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => f (hA.eigenvalues i)) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The quadratic form of `f(A)` in an orthonormal eigenbasis. -/
private theorem run_cfc_quadForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) (u : ι → ℝ) :
    u ⬝ᵥ (cfc f A *ᵥ u) =
      ∑ i, f (hA.eigenvalues i) * ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) i ^ 2 := by
  rw [run_cfc_eq_mul_diagonal_mul hA f, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Parseval identity for the orthonormal eigenbasis of a real symmetric matrix. -/
private theorem run_sum_sq_eigen_coords {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u : ι → ℝ) :
    ∑ i, ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ u) i ^ 2 = ∑ x, u x ^ 2 := by
  have h := run_cfc_quadForm hA (fun _ => 1) u
  rw [cfc_const_one ℝ A (show IsSelfAdjoint A from hA)] at h
  simp only [one_mulVec, one_mul] at h
  rw [← h]
  simp only [dotProduct, sq]

/-- A lower bound of `f` on the eigenvalues is a lower bound of the form of `f(A)`. -/
private theorem run_le_cfc_quadForm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ i, c ≤ f (hA.eigenvalues i)) (u : ι → ℝ) :
    c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (cfc f A *ᵥ u) := by
  rw [run_cfc_quadForm hA, ← run_sum_sq_eigen_coords hA u, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- The eigenvectors of a real symmetric matrix have unit length. -/
private theorem run_sum_sq_eigenvectorBasis {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    ∑ x, (hA.eigenvectorBasis i) x ^ 2 = 1 := by
  rw [← one_pow 2, ← hA.eigenvectorBasis.orthonormal.1 i, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- A lower bound of the form of `A` is a lower bound of its eigenvalues. -/
private theorem run_le_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ u : ι → ℝ, c * ∑ x, u x ^ 2 ≤ u ⬝ᵥ (A *ᵥ u)) (i : ι) : c ≤ hA.eigenvalues i := by
  have h1 := h (⇑(hA.eigenvectorBasis i))
  have h2 : (⇑(hA.eigenvectorBasis i) : ι → ℝ) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
    rw [← run_sum_sq_eigenvectorBasis hA i]
    simp only [dotProduct, sq]
  rwa [hA.mulVec_eigenvectorBasis i, dotProduct_smul, h2, run_sum_sq_eigenvectorBasis hA i,
    smul_eq_mul, mul_one, mul_one] at h1

/-- A function that is nonnegative on the eigenvalues gives a positive semidefinite matrix. -/
private theorem run_cfc_psd {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (h : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (cfc f A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · exact cfc_predicate f A
  · have h1 := run_le_cfc_quadForm hA h u
    simpa using h1

private theorem run_cont (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

omit [DecidableEq ι] in
/-- The square root is monotone: `P² ≼ Q²` gives `P ≼ Q` for `P, Q ≽ 0`. -/
private theorem run_sqrt_mono {P Q : Matrix ι ι ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : ∀ v : ι → ℝ, v ⬝ᵥ ((P * P) *ᵥ v) ≤ v ⬝ᵥ ((Q * Q) *ᵥ v)) : (Q - P).PosSemidef := by
  classical
  have hH : (Q - P).IsHermitian := hQ.1.sub hP.1
  refine hH.posSemidef_iff_eigenvalues_nonneg.2 fun i => ?_
  by_contra hneg
  have hneg' : hH.eigenvalues i < 0 := not_le.1 hneg
  set v : ι → ℝ := ⇑(hH.eigenvectorBasis i) with hv
  set μ := hH.eigenvalues i with hμ
  have hvv : v ⬝ᵥ v = 1 := by
    rw [← run_sum_sq_eigenvectorBasis hH i]
    simp only [dotProduct, sq, hv]
  have he : (Q - P) *ᵥ v = μ • v := hH.mulVec_eigenvectorBasis i
  have hPv : P *ᵥ v = Q *ᵥ v - μ • v := by
    rw [← he, sub_mulVec]
    abel
  have hsq : ∀ {S : Matrix ι ι ℝ}, S.PosSemidef → v ⬝ᵥ ((S * S) *ᵥ v) = (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by
    intro S hS
    have hT : Sᵀ = S := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hS.1
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hT]
  have hQ0 : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by simpa using hQ.dotProduct_mulVec_nonneg v
  have h1 := h v
  rw [hsq hP, hsq hQ, hPv, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, hvv, dotProduct_comm (Q *ᵥ v) v] at h1
  simp only [smul_eq_mul] at h1
  nlinarith [mul_nonneg (neg_nonneg.2 hneg'.le) hQ0, mul_pos_of_neg_of_neg hneg' hneg']

/-- The diagonal of the power `3/2` of a compression: for `R = Rᵀ ≽ 0` and a diagonal projection
`π`, `((πR²π)^{3/2})_xx ≤ (πR³π)_xx`. -/
private theorem run_compress {R p : Matrix ι ι ℝ} (hR : R.PosSemidef) (hp : pᵀ = p)
    (hpp : p * p = p) (hp1 : ∀ v : ι → ℝ, v ⬝ᵥ (p *ᵥ v) ≤ v ⬝ᵥ v) (v : ι → ℝ) :
    v ⬝ᵥ (cfc (fun t : ℝ => t ^ (3 / 2 : ℝ)) (p * (R * R) * p) *ᵥ v) ≤
      (p *ᵥ v) ⬝ᵥ ((R * R * R) *ᵥ (p *ᵥ v)) := by
  have hRT : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hR.1
  have hmT : ∀ {S : Matrix ι ι ℝ}, Sᵀ = S → ∀ a b : ι → ℝ, a ⬝ᵥ (S *ᵥ b) = (S *ᵥ a) ⬝ᵥ b := by
    intro S hS a b
    rw [dotProduct_mulVec, ← mulVec_transpose, hS]
  have hpsd : ∀ {S : Matrix ι ι ℝ}, Sᵀ = S → (∀ a : ι → ℝ, 0 ≤ a ⬝ᵥ (S *ᵥ a)) → S.PosSemidef := by
    intro S hS h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => by simpa using h u
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hS
  have hd0 : ∀ a : ι → ℝ, 0 ≤ a ⬝ᵥ a := fun a => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hp0 : ∀ a : ι → ℝ, a ⬝ᵥ (p *ᵥ a) = (p *ᵥ a) ⬝ᵥ (p *ᵥ a) := fun a => by
    rw [← hmT hp, mulVec_mulVec, hpp]
  set M := R * p * R with hM
  have hMT : Mᵀ = M := by simp only [hM, transpose_mul, hRT, hp, Matrix.mul_assoc]
  have hMq : ∀ a : ι → ℝ, a ⬝ᵥ (M *ᵥ a) = (R *ᵥ a) ⬝ᵥ (p *ᵥ (R *ᵥ a)) := fun a => by
    rw [← hmT hRT, mulVec_mulVec, mulVec_mulVec, hM, Matrix.mul_assoc]
  have hMp : M.PosSemidef := hpsd hMT fun a => by
    rw [hMq, hp0]
    exact hd0 _
  have hMe := hMp.1.posSemidef_iff_eigenvalues_nonneg.1 hMp
  set S := cfc Real.sqrt M with hS
  have hSp : S.PosSemidef := run_cfc_psd hMp.1 fun i => Real.sqrt_nonneg _
  have hST : Sᵀ = S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hSp.1
  have hSS : S * S = M := by
    rw [hS, ← cfc_mul _ _ M (run_cont M _) (run_cont M _)]
    conv_rhs => rw [← cfc_id ℝ M hMp.1]
    refine cfc_congr fun t ht => ?_
    have h0 : 0 ≤ t := by
      rw [hMp.1.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact hMe i
    exact Real.mul_self_sqrt h0
  have hSR : (R - S).PosSemidef := by
    refine run_sqrt_mono hSp hR fun a => ?_
    rw [hSS, hMq, ← mulVec_mulVec, hmT hRT a]
    exact hp1 _
  set B := p * (R * R) * p with hB
  have hBT : Bᵀ = B := by simp only [hB, transpose_mul, hRT, hp, Matrix.mul_assoc]
  have hBp : B.PosSemidef := hpsd hBT fun a => by
    have e : a ⬝ᵥ (B *ᵥ a) = (R *ᵥ (p *ᵥ a)) ⬝ᵥ (R *ᵥ (p *ᵥ a)) := by
      rw [← hmT hRT, ← hmT hp, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hB]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact hd0 _
  have hBe := hBp.1.posSemidef_iff_eigenvalues_nonneg.1 hBp
  set W := p * R * S * R * p with hW
  have hWT : Wᵀ = W := by simp only [hW, transpose_mul, hRT, hp, hST, Matrix.mul_assoc]
  have hWq : ∀ (T : Matrix ι ι ℝ) (a : ι → ℝ), a ⬝ᵥ ((p * R * T * R * p) *ᵥ a) =
      (R *ᵥ (p *ᵥ a)) ⬝ᵥ (T *ᵥ (R *ᵥ (p *ᵥ a))) := fun T a => by
    rw [← hmT hRT, ← hmT hp]
    simp only [← mulVec_mulVec]
  have hWp : W.PosSemidef := hpsd hWT fun a => by
    rw [hW, hWq]
    simpa using hSp.dotProduct_mulVec_nonneg (R *ᵥ (p *ᵥ a))
  have hWW : W * W = B * B * B := by
    have e1 : W * W = p * R * (S * (R * p * R) * S) * R * p := by
      calc W * W = p * R * S * R * (p * p) * R * S * R * p := by
            simp only [hW, Matrix.mul_assoc]
        _ = _ := by rw [hpp]; simp only [Matrix.mul_assoc]
    have e2 : S * (R * p * R) * S = M * M := by
      rw [← hM, ← hSS]
      simp only [Matrix.mul_assoc]
    have e3 : B * B * B = p * R * (R * (p * p) * R * R * (p * p) * R) * R * p := by
      simp only [hB, Matrix.mul_assoc]
    rw [e1, e2, e3, hpp, hM]
    simp only [Matrix.mul_assoc]
  -- the power is the positive root of the cube
  have hWB : cfc (fun t : ℝ => t ^ (3 / 2 : ℝ)) B = W := by
    have hWe := hWp.1.posSemidef_iff_eigenvalues_nonneg.1 hWp
    have h1 : W = cfc Real.sqrt (W ^ 2) := by
      refine Eq.trans ?_ (cfc_comp_pow Real.sqrt 2 W
        ((Matrix.finite_real_spectrum.image _).continuousOn _) hWp.1)
      conv_lhs => rw [← cfc_id ℝ W hWp.1]
      refine cfc_congr fun t ht => ?_
      have h0 : 0 ≤ t := by
        rw [hWp.1.spectrum_real_eq_range_eigenvalues] at ht
        obtain ⟨i, rfl⟩ := ht
        exact hWe i
      exact (Real.sqrt_sq h0).symm
    rw [h1, sq, hWW, show B * B * B = B ^ 3 by rw [pow_succ, pow_two]]
    refine Eq.trans ?_ (cfc_comp_pow Real.sqrt 3 B
      ((Matrix.finite_real_spectrum.image _).continuousOn _) hBp.1)
    refine cfc_congr fun t ht => ?_
    have h0 : 0 ≤ t := by
      rw [hBp.1.spectrum_real_eq_range_eigenvalues] at ht
      obtain ⟨i, rfl⟩ := ht
      exact hBe i
    change t ^ (3 / 2 : ℝ) = Real.sqrt (t ^ 3)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  rw [hWB, hW, hWq]
  have h2 : 0 ≤ (R *ᵥ (p *ᵥ v)) ⬝ᵥ ((R - S) *ᵥ (R *ᵥ (p *ᵥ v))) := by
    simpa using hSR.dotProduct_mulVec_nonneg (R *ᵥ (p *ᵥ v))
  rw [sub_mulVec, dotProduct_sub] at h2
  have h3 : (p *ᵥ v) ⬝ᵥ ((R * R * R) *ᵥ (p *ᵥ v)) =
      (R *ᵥ (p *ᵥ v)) ⬝ᵥ (R *ᵥ (R *ᵥ (p *ᵥ v))) := by
    rw [← hmT hRT]
    simp only [← mulVec_mulVec]
  rw [h3]
  linarith

end Met

/-- `C⁻¹ = R⁻¹G⁻¹R⁻¹`: at `1/2 ≤ y` an inverse bound `‖G⁻¹‖ ≤ t` gives `‖C⁻¹‖ ≤ 2t/β`. -/
private theorem run_inv {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 1 / 2 ≤ d.y x)
    (hdet : IsUnit d.G.det) {t : ℝ} (h : OpNormLe d.G⁻¹ t) :
    IsUnit d.C.det ∧ OpNormLe d.C⁻¹ (2 * t / d.β) := by
  have hy0 : ∀ x, 0 < d.y x := fun x => by linarith [hy x]
  obtain ⟨r, hr⟩ : ∃ r : Site l → ℝ, ∀ x, r x = Real.sqrt (d.y x) := ⟨_, fun _ => rfl⟩
  have hr0 : ∀ x, 0 < r x := fun x => by rw [hr]; exact Real.sqrt_pos.2 (hy0 x)
  have hr2 : ∀ x, r x ^ 2 = d.y x := fun x => by rw [hr, Real.sq_sqrt (hy0 x).le]
  have hC : d.C = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) * d.G *
      diagonal (fun a => ((r a : ℝ) : ℂ)) := by
    ext a b
    simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply, hr]
    push_cast
    ring
  have hu1 : ∀ x, ((d.β * r x : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (mul_pos hβ (hr0 x)).ne'
  have hu2 : ∀ x, ((r x : ℝ) : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hr0 x).ne'
  have hCdet : IsUnit d.C.det := by
    rw [hC, det_mul, det_mul, det_diagonal, det_diagonal]
    exact ((IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ => hu1 a)).mul hdet).mul
      (IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun a _ => hu2 a))
  have hCi : d.C⁻¹ = diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹) * d.G⁻¹ *
      diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have e1 : diagonal (fun a => ((r a : ℝ) : ℂ)) * diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hu2 x))
    have e2 : diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) *
        diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hu1 x))
    rw [hC]
    calc _ = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)) * (d.G *
          (diagonal (fun a => ((r a : ℝ) : ℂ)) * diagonal (fun a => ((r a : ℝ) : ℂ)⁻¹)) * d.G⁻¹) *
          diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [e1, Matrix.mul_one, mul_nonsing_inv _ hdet, Matrix.mul_one, e2]
  refine ⟨hCdet, fun v => ?_⟩
  have hinv : ∀ x, (r x ^ 2)⁻¹ ≤ 2 := fun x => by
    rw [hr2]
    exact inv_le_of_inv_le₀ two_pos (by linarith [hy x])
  obtain ⟨w, hw⟩ : ∃ w : Site l → ℂ, w = diagonal (fun a => ((d.β * r a : ℝ) : ℂ)⁻¹) *ᵥ v :=
    ⟨_, rfl⟩
  have h1 : ∑ x, ‖w x‖ ^ 2 ≤ 2 / d.β ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hw, mulVec_diagonal, norm_mul, mul_pow, norm_inv,
      Complex.norm_of_nonneg (mul_pos hβ (hr0 x)).le]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [inv_pow, mul_pow, mul_inv, div_eq_mul_inv, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hinv x) (by positivity)
  have h2 : ∑ x, ‖(d.C⁻¹ *ᵥ v) x‖ ^ 2 ≤ 2 * ∑ x, ‖(d.G⁻¹ *ᵥ w) x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hCi, ← mulVec_mulVec, ← hw, ← mulVec_mulVec, mulVec_diagonal, norm_mul, mul_pow, norm_inv,
      Complex.norm_of_nonneg (hr0 x).le, inv_pow]
    exact mul_le_mul_of_nonneg_right (hinv x) (sq_nonneg _)
  calc ∑ x, ‖(d.C⁻¹ *ᵥ v) x‖ ^ 2 ≤ 2 * (t ^ 2 * (2 / d.β ^ 2 * ∑ x, ‖v x‖ ^ 2)) :=
        h2.trans (mul_le_mul_of_nonneg_left ((h w).trans
          (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) two_pos.le)
    _ = (2 * t / d.β) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by ring

/-- For `C⁻¹ = L − i` with `L` symmetric, the diagonal of `N_ω` is that of `ω(L² + ω²)⁻¹`. -/
private theorem run_passive (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 0 < w) (x : Site l) :
    (passiveN d.C w x x).re = passive w (realL d) x x := by
  set L := realL d with hLdef
  have hsa : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]; exact hL
  set N := passive w L with hN
  have hfin : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ L) := fun f =>
    (Matrix.finite_real_spectrum (A := L)).continuousOn f
  have hNL : N * L = L * N := by
    have h := (cfc_commute_cfc (fun t : ℝ => w / (t ^ 2 + w ^ 2)) id L).eq
    rwa [cfc_id ℝ L hsa] at h
  have hNw : N * (L * L + (w ^ 2) • 1) = w • (1 : Matrix (Site l) (Site l) ℝ) := by
    have e1 : L * L + (w ^ 2) • (1 : Matrix (Site l) (Site l) ℝ) =
        cfc (fun t : ℝ => t ^ 2 + w ^ 2) L := by
      rw [cfc_add_const (w ^ 2) (fun t : ℝ => t ^ 2) L (hfin _) hsa, cfc_pow_id L 2 hsa,
        Algebra.algebraMap_eq_smul_one, pow_two L]
    have e2 : w • (1 : Matrix (Site l) (Site l) ℝ) = cfc (fun _ : ℝ => w) L := by
      rw [cfc_const w L hsa, Algebra.algebraMap_eq_smul_one]
    rw [e1, e2, hN, passive, ← cfc_mul _ _ L (hfin _) (hfin _)]
    refine cfc_congr fun t _ => ?_
    have : t ^ 2 + w ^ 2 ≠ 0 := by positivity
    field_simp
  set Lc : Matrix (Site l) (Site l) ℂ := L.map Complex.ofReal with hLc
  set Nc : Matrix (Site l) (Site l) ℂ := N.map Complex.ofReal with hNc
  have hmm : ∀ A B : Matrix (Site l) (Site l) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have hcomm : Nc * Lc = Lc * Nc := by rw [hNc, hLc, ← hmm, ← hmm, hNL]
  have hNc2 : Nc * (Lc * Lc + ((w : ℂ) ^ 2) • 1) = (w : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have h := congrArg (fun M : Matrix (Site l) (Site l) ℝ => M.map Complex.ofReal) hNw
    simp only [hmm] at h
    have e1 : (L * L + (w ^ 2) • (1 : Matrix (Site l) (Site l) ℝ)).map Complex.ofReal =
        Lc * Lc + ((w : ℂ) ^ 2) • 1 := by
      rw [hLc, ← hmm]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have e2 : (w • (1 : Matrix (Site l) (Site l) ℝ)).map Complex.ofReal = (w : ℂ) • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rwa [e1, e2] at h
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hR : passiveC d.C w = (w : ℂ)⁻¹ • ((Lc + (Complex.I * w) • 1) * Nc) := by
    unfold passiveC
    rw [hroot]
    refine Matrix.inv_eq_right_inv ?_
    have e : Lc - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) -
        (Complex.I * ((w - 1 : ℝ) : ℂ)) • 1 = Lc - (Complex.I * w) • 1 := by
      rw [sub_sub, ← add_smul]; congr 2; push_cast; ring
    rw [e, Matrix.mul_smul, ← Matrix.mul_assoc]
    have e2 : (Lc - (Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ)) *
        (Lc + (Complex.I * w) • 1) = Lc * Lc + ((w : ℂ) ^ 2) • 1 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      have : Complex.I * (w : ℂ) * (Complex.I * w) = -(w : ℂ) ^ 2 := by
        linear_combination (w : ℂ) ^ 2 * hI
      rw [this, neg_smul]; abel
    have e3 : (Lc * Lc + ((w : ℂ) ^ 2) • 1) * Nc = Nc * (Lc * Lc + ((w : ℂ) ^ 2) • 1) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, ← hcomm,
        Matrix.mul_assoc]
      simp
    rw [e2, e3, hNc2, smul_smul, inv_mul_cancel₀ hwc, one_smul]
  have hLh : Lcᴴ = Lc := by
    ext i j
    have h := congrFun (congrFun hL i) j
    simp only [transpose_apply] at h
    simp [hLc, h]
  have hNs : N.IsSymm := by
    have h : IsSelfAdjoint N := cfc_predicate _ _
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hNh : Ncᴴ = Nc := by
    ext i j
    have h := congrFun (congrFun hNs i) j
    simp only [transpose_apply] at h
    simp [hNc, h]
  have hfin' : passiveN d.C w = Nc := by
    unfold passiveN
    rw [hR, conjTranspose_smul, conjTranspose_mul, conjTranspose_add, conjTranspose_smul,
      conjTranspose_one, hLh, hNh]
    have e1 : star ((w : ℂ)⁻¹) = (w : ℂ)⁻¹ := by simp
    have e2 : star (Complex.I * (w : ℂ)) = -(Complex.I * w) := by simp
    rw [e1, e2, ← smul_sub, Matrix.add_mul, Matrix.mul_add, hcomm]
    have e3 : Lc * Nc + ((Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ)) * Nc -
        (Lc * Nc + Nc * ((-(Complex.I * w)) • (1 : Matrix (Site l) (Site l) ℂ))) =
        (2 * (Complex.I * w)) • Nc := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, neg_smul, two_mul,
        add_smul]
      abel
    rw [e3, smul_smul, smul_smul]
    have : (2 * Complex.I)⁻¹ * (w : ℂ)⁻¹ * (2 * (Complex.I * w)) = 1 := by
      have := Complex.I_ne_zero
      field_simp
    rw [this, one_smul]
  rw [hfin']
  simp [hNc]

/-- `2^{2.47}/(1 − 2^{−.47}) ≤ 20`, the constant of (15.7) [co:diag] at `p = 1.47`. -/
private theorem run_num : (2 : ℝ) ^ ((1.47 : ℝ) + 1) / (1 - 2 ^ (1 - (1.47 : ℝ))) ≤ 20 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 ^ (0.47 : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ Real.rpow_pos_of_pos two_pos _
  have h100 : a ^ 100 = 2 ^ 47 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast]
    norm_num
  have h1 : 1.385 ≤ a := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) ha0.le (by norm_num : 100 ≠ 0)
    rw [h100] at this
    norm_num at this
  have h2 : a ≤ 1.386 := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) (by norm_num : 100 ≠ 0)
    rw [h100] at this
    norm_num at this
  have e1 : (2 : ℝ) ^ ((1.47 : ℝ) + 1) = 4 * a := by
    rw [ha, show (1.47 : ℝ) + 1 = 2 + 0.47 by norm_num, Real.rpow_add two_pos]
    norm_num
  have e2 : (2 : ℝ) ^ (1 - (1.47 : ℝ)) = a⁻¹ := by
    rw [ha, ← Real.rpow_neg two_pos.le]
    norm_num
  rw [e1, e2]
  have h3 : 1 - a⁻¹ = (a - 1) / a := by field_simp
  rw [h3, div_div_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- **The metric lines at an incoming state**: at a positive solution with `1/2 ≤ y ≤ 2`, `β ≤ 1`,
`‖G⁻¹‖ ≤ t`, `1 + 2t ≤ K` and the passive diagonals at `C_P`, the metrics of every partition into
cells satisfy `MetOK` at `20C_P`. -/
private theorem run_met {κ : Type} (d : RespData l) (cell : Site l → κ) (hd : RootState d)
    (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) (hβ1 : d.β ≤ 1) {t CP : ℝ} (ht : 0 ≤ t)
    (hdet : IsUnit d.G.det) (hG : OpNormLe d.G⁻¹ t) (hm : 1 + 2 * t ≤ d.m) (hCP : 0 ≤ CP)
    (hpass : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re ≤ CP * (d.m * d.mass x)) :
    MetOK (20 * CP) d cell := by
  classical
  obtain ⟨hLs, hroot⟩ := conjPassiveCol_lap d hd
  rw [Complex.ofReal_one, mul_one] at hroot
  have hβ := hd.1
  have hm0 := hd.2.1
  obtain ⟨-, hCi⟩ := run_inv hβ (fun x => (hy x).1) hdet hG
  set L := realL d with hL
  have hLH : L.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hLs
  set Λ := 2 * t / d.β with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  -- the eigenvalues of `L`
  have hLv : ∀ v : Site l → ℝ, (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ Λ ^ 2 * (v ⬝ᵥ v) := by
    intro v
    have h1 := hCi fun x => (v x : ℂ)
    have e1 : ∀ x, (d.C⁻¹ *ᵥ fun x => (v x : ℂ)) x = ((L *ᵥ v) x : ℂ) - Complex.I * v x := by
      intro x
      rw [hroot, sub_mulVec, Pi.sub_apply, smul_mulVec, one_mulVec]
      simp [mulVec, dotProduct]
    have h2 : (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ ∑ x, ‖(d.C⁻¹ *ᵥ fun x => (v x : ℂ)) x‖ ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [e1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      nlinarith [sq_nonneg (v x)]
    refine h2.trans (h1.trans (le_of_eq ?_))
    simp only [dotProduct, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [sq]
  have hLe : ∀ i, hLH.eigenvalues i ^ 2 ≤ Λ ^ 2 := by
    intro i
    set v : Site l → ℝ := ⇑(hLH.eigenvectorBasis i) with hv
    have hvv : v ⬝ᵥ v = 1 := by
      rw [← run_sum_sq_eigenvectorBasis hLH i]
      simp only [dotProduct, sq, hv]
    have he : L *ᵥ v = hLH.eigenvalues i • v := hLH.mulVec_eigenvectorBasis i
    have h1 := hLv v
    rw [he, smul_dotProduct, dotProduct_smul, hvv] at h1
    simp only [smul_eq_mul, mul_one] at h1
    rwa [sq]
  -- the root of `|C|^{.98}`
  set R := cfc (fun s : ℝ => (1 + s ^ 2) ^ (-(0.245 : ℝ))) L with hR
  have hb : ∀ s : ℝ, 0 < 1 + s ^ 2 := fun s => by positivity
  have hRp : R.PosSemidef := run_cfc_psd hLH fun i => Real.rpow_nonneg (hb _).le _
  have hRR : R * R = dpow 0.98 L := by
    rw [hR, ← cfc_mul _ _ L (run_cont L _) (run_cont L _), dpow]
    refine cfc_congr fun s _ => ?_
    rw [← Real.rpow_add (hb s)]
    norm_num
  have hRRR : R * R * R = dpow 1.47 L := by
    rw [hRR, hR, dpow, ← cfc_mul _ _ L (run_cont L _) (run_cont L _), dpow]
    refine cfc_congr fun s _ => ?_
    change (1 + s ^ 2) ^ (-(0.98 : ℝ) / 2) * (1 + s ^ 2) ^ (-(0.245 : ℝ)) = _
    rw [← Real.rpow_add (hb s)]
    norm_num
  have hAform : ∀ v : Site l → ℝ, v ⬝ᵥ (dpow 0.98 L *ᵥ v) ≤ v ⬝ᵥ v := by
    intro v
    rw [dpow, run_cfc_quadForm hLH]
    refine (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (hLH.eigenvalues i)])
        (by norm_num))).trans ?_
    rw [run_sum_sq_eigen_coords hLH v]
    simp only [dotProduct, sq, le_refl]
  have hAlow : ∀ v : Site l → ℝ, (1 + Λ)⁻¹ * ∑ x, v x ^ 2 ≤ v ⬝ᵥ (dpow 0.98 L *ᵥ v) := by
    refine fun v => run_le_cfc_quadForm hLH (fun i => ?_) v
    have h1 : 1 + hLH.eigenvalues i ^ 2 ≤ (1 + Λ) ^ 2 := by nlinarith [hLe i]
    calc (1 + Λ)⁻¹ = ((1 + Λ) ^ 2) ^ (-(1 / 2) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
          norm_num
      _ ≤ (1 + hLH.eigenvalues i ^ 2) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (hb _) h1 (by norm_num)
      _ ≤ (1 + hLH.eigenvalues i ^ 2) ^ (-(0.98 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (hLH.eigenvalues i)])
            (by norm_num)
  refine ⟨hβ, hy, fun i => ?_⟩
  -- the block of the cell
  set p : Matrix (Site l) (Site l) ℝ := diagonal fun x => if cell x = i then 1 else 0 with hp
  have hpT : pᵀ = p := diagonal_transpose _
  have hpp : p * p = p := by
    rw [hp, diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  have hp1 : ∀ v : Site l → ℝ, v ⬝ᵥ (p *ᵥ v) ≤ v ⬝ᵥ v := fun v => by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hp, mulVec_diagonal]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, mul_zero]
      exact mul_self_nonneg _
  have hB : cellBlock cell i (dpow 0.98 L) = p * (R * R) * p := by
    rw [hRR]
    ext x z
    rw [hp, mul_diagonal, diagonal_mul]
    simp only [cellBlock, of_apply]
    by_cases h1 : cell x = i <;> by_cases h2 : cell z = i <;> simp [h1, h2]
  set B := cellBlock cell i (dpow 0.98 L) with hBdef
  have hBform : ∀ v : Site l → ℝ, v ⬝ᵥ (B *ᵥ v) = (p *ᵥ v) ⬝ᵥ (dpow 0.98 L *ᵥ (p *ᵥ v)) := by
    intro v
    rw [hB, hRR, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose, hpT]
  have hRT : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hRp.1
  have hBH : B.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hB]
    simp only [transpose_mul, hRT, hpT, Matrix.mul_assoc]
  have hB0 : ∀ k, 0 ≤ hBH.eigenvalues k := run_le_eigenvalues hBH fun u => by
    rw [zero_mul, hBform]
    exact (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)).trans (hAlow _)
  have hB1 : ∀ k, hBH.eigenvalues k ≤ 1 := by
    intro k
    set v : Site l → ℝ := ⇑(hBH.eigenvectorBasis k) with hv
    have hvv : v ⬝ᵥ v = 1 := by
      rw [← run_sum_sq_eigenvectorBasis hBH k]
      simp only [dotProduct, sq, hv]
    have he : B *ᵥ v = hBH.eigenvalues k • v := hBH.mulVec_eigenvectorBasis k
    have h1 : v ⬝ᵥ (B *ᵥ v) ≤ v ⬝ᵥ v := by
      rw [hBform]
      refine (hAform _).trans (le_trans (le_of_eq ?_) (hp1 v))
      rw [dotProduct_mulVec, ← mulVec_transpose, hpT, mulVec_mulVec, hpp, dotProduct_comm]
    rw [he, dotProduct_smul, hvv] at h1
    simpa using h1
  have hZ : cellZ d cell i = cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B := rfl
  rw [hZ]
  refine ⟨?_, ?_, fun v hv => ?_, fun x => ?_⟩
  · have h : IsSelfAdjoint (cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B) := cfc_predicate _ B
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  · have e : 1 - cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B =
        cfc (fun s : ℝ => 1 - s ^ (3 / 4 : ℝ)) B := by
      rw [cfc_sub _ _ B (run_cont B _) (run_cont B _)]
      congr 1
      exact (cfc_const_one ℝ B hBH).symm
    rw [e]
    exact run_cfc_psd hBH fun k => sub_nonneg.2 (Real.rpow_le_one (hB0 k) (hB1 k) (by norm_num))
  · have hpv : p *ᵥ v = v := by
      funext x
      rw [hp, mulVec_diagonal]
      split_ifs with h
      · rw [one_mul]
      · rw [zero_mul, hv x h]
    have h1 := hAlow v
    have h2 : v ⬝ᵥ (B *ᵥ v) ≤ v ⬝ᵥ (cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B *ᵥ v) := by
      have e : B = cfc (fun s : ℝ => s) B := (cfc_id' ℝ B hBH).symm
      conv_lhs => rw [e]
      rw [run_cfc_quadForm hBH, run_cfc_quadForm hBH]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rcases (hB0 k).eq_or_lt with h0 | h0
      · rw [← h0]
        exact Real.rpow_nonneg le_rfl _
      · conv_lhs => rw [← Real.rpow_one (hBH.eigenvalues k)]
        exact Real.rpow_le_rpow_of_exponent_ge h0 (hB1 k) (by norm_num)
    rw [hBform, hpv] at h2
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => sq_nonneg _))
      (h1.trans h2)
    rw [inv_eq_one_div, div_le_div_iff₀ hm0 (by positivity), one_mul, hΛ]
    have : d.β * (1 + 2 * t / d.β) = d.β + 2 * t := by field_simp
    rw [this]
    linarith
  · have hZZ : cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B * cfc (fun s : ℝ => s ^ (3 / 4 : ℝ)) B =
        cfc (fun s : ℝ => s ^ (3 / 2 : ℝ)) (p * (R * R) * p) := by
      rw [← hB, ← cfc_mul _ _ B (run_cont B _) (run_cont B _)]
      refine cfc_congr fun s hs => ?_
      rw [hBH.spectrum_real_eq_range_eigenvalues] at hs
      obtain ⟨k, rfl⟩ := hs
      rw [← Real.rpow_add_of_nonneg (hB0 k) (by norm_num) (by norm_num)]
      norm_num
    have hdiag : ∀ M : Matrix (Site l) (Site l) ℝ,
        (Pi.single x 1 : Site l → ℝ) ⬝ᵥ (M *ᵥ Pi.single x 1) = M x x := fun M => by simp
    have h1 := run_compress hRp hpT hpp hp1 (Pi.single x 1)
    rw [hdiag, ← hZZ, hRRR] at h1
    have hw : ∀ z, d.m * d.mass z = d.β * d.y z ^ 2 := fun z => by
      simp only [RespData.mass, RespData.h]
      field_simp
    have h2 : dpow 1.47 L x x ≤ 20 * CP * (d.β * d.y x ^ 2) := by
      have h3 := diag_le (p := 1.47) (by norm_num) (by norm_num) hLs
        (w := fun z => d.β * d.y z ^ 2) (Cp := CP) (fun k z => by
          have h4 := hpass (2 ^ k) (one_le_pow₀ (by norm_num)) z
          rwa [run_passive d hroot hLs (by positivity) z, hw] at h4) x
      refine h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right run_num hCP) ?_)
      positivity
    have h5 : (p *ᵥ Pi.single x 1) ⬝ᵥ (dpow 1.47 L *ᵥ (p *ᵥ Pi.single x 1)) ≤
        20 * CP * (d.β * d.y x ^ 2) := by
      by_cases hx : cell x = i
      · have e : p *ᵥ Pi.single x 1 = Pi.single x 1 := by
          rw [hp]
          funext z
          rw [mulVec_diagonal]
          by_cases hz : z = x
          · subst hz
            simp [hx]
          · simp [hz]
        rw [e, hdiag]
        exact h2
      · have e : p *ᵥ Pi.single x 1 = 0 := by
          rw [hp]
          funext z
          rw [mulVec_diagonal]
          by_cases hz : z = x
          · subst hz
            simp [hx]
          · simp [hz]
        rw [e]
        simp only [zero_dotProduct]
        positivity
    refine h1.trans (h5.trans (le_of_eq ?_))
    field_simp

/-- The hopping has range one. -/
private theorem run_hopping_range {x z : Site l} (h : hopping l x z ≠ 0) :
    torusDist x z ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have h0 : ∀ a : ZMod l, cyclicDist a a ≤ 1 := fun a => by simp [cyclicDist]
  have hp : ∀ a : ZMod l, cyclicDist a (a + 1) ≤ 1 := fun a => by
    refine (min_le_right _ _).trans ?_
    rwa [add_sub_cancel_left]
  have hm : ∀ a : ZMod l, cyclicDist a (a - 1) ≤ 1 := fun a => by
    refine (min_le_left _ _).trans ?_
    rwa [sub_sub_cancel]
  have hz : z = x + (1, 0) ∨ z = x - (1, 0) ∨ z = x + (0, 1) ∨ z = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp [hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])
  unfold torusDist
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero] <;>
    exact max_le (by first | exact h0 _ | exact hp _ | exact hm _)
      (by first | exact h0 _ | exact hp _ | exact hm _)

/-- Each row of the hopping has absolute sum at most four. -/
private theorem run_hopping_row (x : Site l) : ∑ z, ‖hopping l x z‖ ≤ 4 := by
  have hite : ∀ (P : Prop) [Decidable P], ‖(if P then (1 : ℂ) else 0)‖ = if P then 1 else 0 :=
    fun P _ => by split_ifs <;> simp
  calc ∑ z, ‖hopping l x z‖ ≤ ∑ z : Site l,
        ((if z = x + (1, 0) then (1 : ℝ) else 0) + (if z = x - (1, 0) then 1 else 0) +
          (if z = x + (0, 1) then 1 else 0) + (if z = x - (0, 1) then 1 else 0)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        simp only [hopping, of_apply]
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans ?_) ?_)) ?_ <;> simp only [hite] <;> rfl
    _ = 4 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num

/-- The entries of the hopping are real. -/
private theorem run_hopping_im (x z : Site l) : (hopping l x z).im = 0 := by
  simp only [hopping, of_apply, Complex.add_im]
  split_ifs <;> simp

/-- A real matrix of operator norm at most one has entries of modulus at most one. -/
private theorem run_entry_le {M : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (h : OpNormLe (M.map Complex.ofReal) t) (ht : 0 ≤ t) (ht1 : t ≤ 1) (x z : Site l) :
    |M x z| ≤ 1 := by
  have h1 := h (Pi.single z 1)
  have e : ∑ a, ‖(Pi.single z (1 : ℂ) : Site l → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e, mul_one, mulVec_single_one] at h1
  have h2 : ‖(M x z : ℂ)‖ ^ 2 ≤ t ^ 2 :=
    (Finset.single_le_sum (f := fun a => ‖(M.map Complex.ofReal).col z a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h1
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) ht two_ne_zero).1 h2 |>.trans ht1

/-- One installed correction (15.1) [co:metric] at a state with small width: its entries have
modulus at most one by the norm bound (15.2) [co:rank], and it vanishes beyond the cell
diameter. -/
private theorem run_correction {Ω κ : Type*} (c : StageCorr' l Ω κ) (j : ℕ) (ω : Ω)
    (d : RespData l) (𝔟 C Cc : ℝ) (h𝔟 : 1 ≤ 𝔟) (hC : 1 ≤ C) (hβ : 0 < d.β) (hβ1 : d.β ≤ 1)
    (hL : (realL d).IsSymm) (hA : c.AllowedAt' (𝔟 ^ (-bcExp)) j ω d)
    (hG : CellGeom d (c.cell j) Cc) (hy : ∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C)
    (hGinv : OpNormLe d.G⁻¹ (𝔟 ^ dExp))
    (hsmall : 1.3 * C ^ (1.735 : ℝ) * d.β ^ (0.265 : ℝ) ≤ 1) :
    (∀ x z, |stageCorrE' c j ω x z| ≤ 1) ∧
      ∀ x z, stageCorrE' c j ω x z ≠ 0 → (torusDist x z : ℝ) ≤ Cc / Real.sqrt d.h := by
  let c' : StageCorr' l Unit κ := ⟨fun _ => c.cell j, fun _ _ => c.V j ω, fun _ _ => c.Φ j ω⟩
  have hn := stageCorrE'_normLe c' (fun _ _ => d) 𝔟 C 0 h𝔟 hC (fun _ _ _ => ⟨hβ, hβ1⟩)
    (fun _ _ _ => hL) (fun _ _ _ => hA) 0 () le_rfl hy hGinv
  have hr := stageCorrE'_range c' (fun _ _ => d) Cc 0 (fun _ _ _ => hG) 0 () le_rfl
  refine ⟨fun x z => run_entry_le (M := stageCorrE' c j ω) hn ?_ ?_ x z, hr⟩
  · have h𝔟0 : 0 < 𝔟 := by linarith
    have hC0 : 0 < C := by linarith
    positivity
  · have h𝔟0 : 0 < 𝔟 := by linarith
    have hC0 : 0 < C := by linarith
    have h1 : 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) ≤ 1 := by
      rw [← Real.rpow_add h𝔟0]
      exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟 (by norm_num [dExp, bcExp])
    calc 1.3 * C ^ (1.735 : ℝ) * 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) * d.β ^ (0.265 : ℝ)
        = (1.3 * C ^ (1.735 : ℝ) * d.β ^ (0.265 : ℝ)) *
            (𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp)) := by ring
      _ ≤ 1 * 1 := mul_le_mul hsmall h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- The entries of `H^{sc}`: `Y` times the hopping, the corrections, and `Y (X − E)` on the
diagonal. -/
private theorem run_apply {Ω κc : Type} (E Y : ℝ) (hY : Y ≠ 0) (c : StageCorr' l Ω κc)
    (ω : Ω) (j : ℕ) (X : Site l → ℝ) (x z : Site l) :
    scaledHam E Y c ω j X x z = (Y : ℂ) * hopping l x z +
      ((∑ j' ∈ Finset.range j, stageCorrE' c j' ω x z : ℝ) : ℂ) +
      (if x = z then ((Y * (X x - E) : ℝ) : ℂ) else 0) := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY
  simp only [scaledHam, respHam', stageBase', stageBaseE, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, diagonal_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> push_cast <;> field_simp <;> ring

/-! ### The terminal matrix -/

/-- The terminal matrix: it is real symmetric, its range is that of the corrections, and its rows
are bounded by the hopping, the potential and the number of sites of the ball of the range. -/
private theorem run_installed {Ω κc : Type} (E Y : ℝ) (hY : 0 < Y) (c : StageCorr' l Ω κc) (ω : Ω)
    (j : ℕ) (X : Site l → ℝ) {R : ℝ} (hR : 1 ≤ R) (hE : |E| ≤ 4) (hX : ∀ x, |X x| ≤ 1)
    (h1 : ∀ i < j, ∀ x z, |stageCorrE' c i ω x z| ≤ 1)
    (h2 : ∀ i < j, ∀ x z, stageCorrE' c i ω x z ≠ 0 → (torusDist x z : ℝ) ≤ R) :
    RealSym (scaledHam E Y c ω j X) ∧ Host.RangeLe (scaledHam E Y c ω j X) R ∧
      Host.RowSumLe (scaledHam E Y c ω j X) (9 * Y + j * (2 * R + 1) ^ 2) := by
  have hsum0 : ∀ x z, R < (torusDist x z : ℝ) →
      ∑ j' ∈ Finset.range j, stageCorrE' c j' ω x z = 0 := fun x z hxz =>
    Finset.sum_eq_zero fun i hi => by
      by_contra h
      exact absurd (h2 i (Finset.mem_range.1 hi) x z h) (not_le.2 hxz)
  have hne : ∀ x z : Site l, R < (torusDist x z : ℝ) → x ≠ z := by
    rintro x z hxz rfl
    have h0 : torusDist x x = 0 := by simp [torusDist, cyclicDist]
    rw [h0, Nat.cast_zero] at hxz
    linarith
  refine ⟨⟨?_, fun x z => ?_⟩, fun x z hxz => ?_, fun x => ?_⟩
  · ext x z
    have e1 : hopping l z x = hopping l x z :=
      congrFun (congrFun (hopping_transpose_eq (l := l)) x) z
    have e2 : ∀ i, stageCorrE' c i ω z x = stageCorrE' c i ω x z := fun i =>
      congrFun (congrFun (stageCorrE'_isSymm c i ω) x) z
    have e3 : star (hopping l x z) = hopping l x z :=
      Complex.conj_eq_iff_im.2 (run_hopping_im x z)
    rw [conjTranspose_apply, run_apply E Y hY.ne', run_apply E Y hY.ne', star_add, star_add,
      star_mul', e1, e3]
    simp only [e2]
    congr 1
    · congr 1
      · rw [Complex.star_def, Complex.conj_ofReal]
      · rw [Complex.star_def, Complex.conj_ofReal]
    · by_cases h : x = z
      · subst h
        rw [ite_eq_left rfl, Complex.star_def, Complex.conj_ofReal]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
  · rw [run_apply E Y hY.ne']
    have := run_hopping_im x z
    split_ifs <;> simp [this]
  · rw [run_apply E Y hY.ne', hsum0 x z hxz, ite_eq_right (hne x z hxz)]
    have : hopping l x z = 0 := by
      by_contra h
      have h3 : (torusDist x z : ℝ) ≤ 1 := by exact_mod_cast run_hopping_range h
      linarith
    rw [this]
    simp
  · set T := ⌊R⌋₊ with hT
    have hterm : ∀ z, ‖scaledHam E Y c ω j X x z‖ ≤ Y * ‖hopping l x z‖ +
        (if torusDist x z ≤ T then (j : ℝ) else 0) + (if x = z then 5 * Y else 0) := by
      intro z
      rw [run_apply E Y hY.ne']
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
      · rw [Complex.norm_real, Real.norm_eq_abs]
        split_ifs with h
        · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_card_nsmul _ _ 1 fun i hi => h1 i (Finset.mem_range.1 hi) x z).trans
            (le_of_eq ?_)
          simp
        · rw [hsum0 x z ((Nat.floor_lt (by linarith)).1 (not_le.1 h)), abs_zero]
      · split_ifs with h
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hY]
          have := (abs_sub (X x) E).trans (add_le_add (hX x) hE)
          nlinarith
        · simp
    refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ x), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_left (run_hopping_row x) hY.le
    have h4 : ((Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card : ℝ) ≤
        (2 * R + 1) ^ 2 := by
      have h5 : ((Finset.univ.filter fun z : Site l => torusDist x z ≤ T).card : ℝ) ≤
          (2 * (T : ℝ) + 1) ^ 2 := by exact_mod_cast run_card_ball x T
      have h6 : (T : ℝ) ≤ R := Nat.floor_le (by linarith)
      exact h5.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith

omit [NeZero l] in
/-- The pencil in the rescaled units: `Y(H − E) − β diag(ν/Y) = Y(H − E − γe^{−s}diag ν)`. -/
private theorem run_pencilY (H : Matrix (Site l) (Site l) ℂ) (E Y v : ℝ) (hY : Y ≠ 0)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ))) 0 (Y ^ 2 * v)
      (fun x => ν x / (Y : ℂ)) = (Y : ℂ) • fieldPencil H E v ν := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext a b
  simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_zero,
    zero_mul, sub_zero, diagonal_apply, Complex.ofReal_mul, Complex.ofReal_pow]
  split_ifs
  · field_simp
  · ring

/-- The state identity: the terminal state of Proposition 8 [wa:prop] is the response state of
Lemma 13 [as:entrance] with `K = 𝔪/Y`, `β = Y²·remVar(1/𝔪, s)`, the matrix `Y(H₀ + X − E)` and the
field `ν/Y`. -/
private theorem run_state (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 Y s : ℝ) (h𝔪 : 𝔪 ≠ 0) (hY : Y ≠ 0)
    (X : Site l → ℝ) (ν : Site l → ℂ) :
    baseData H0 E (1 / 𝔪) Y (X, s) ν = Host.resp (𝔪 / Y) (Y ^ 2 * remVar (1 / 𝔪) s)
      ((Y : ℂ) • (respHam' H0 X - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)))
      (fun x => ν x / (Y : ℂ)) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  have e1 : 1 / (1 / 𝔪 * Y) = 𝔪 / Y := by field_simp
  have e2 : ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν)⁻¹ =
      ((Y : ℂ) • fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν)⁻¹ := by
    set P := fieldPencil (respHam' H0 X) E (remVar (1 / 𝔪) s) ν with hP
    by_cases h : IsUnit P.det
    · have h1 := Matrix.inv_smul' P (Units.mk0 (Y : ℂ) hYc) h
      rw [show (Units.mk0 (Y : ℂ) hYc) • P = (Y : ℂ) • P from rfl] at h1
      rw [h1]
      ext a b
      simp [Units.smul_def]
    · have h' : ¬ IsUnit ((Y : ℂ) • P).det := by
        rw [Matrix.det_smul]
        intro h1
        exact h (isUnit_of_mul_isUnit_right h1)
      rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', smul_zero]
  unfold baseData Host.resp Host.green
  rw [run_pencilY (respHam' H0 X) E Y (remVar (1 / 𝔪) s) hY ν, e1]
  simp only [e2]

/-- The positive root of a response state. -/
private theorem run_root {K β : ℝ} {H : Matrix (Site l) (Site l) ℂ} {ν : Site l → ℂ}
    (h : RootState (Host.resp K β H ν)) : IsPositiveRoot H 0 β ν := by
  obtain ⟨-, -, H', E', -, hν, hG⟩ := h
  have hG' : (fieldPencil H 0 β ν)⁻¹ = (fieldPencil H' E' β ν)⁻¹ := hG
  refine ⟨?_, fun x => ?_, hν.2.2⟩
  · rw [← isUnit_nonsing_inv_det_iff, hG']
    exact isUnit_nonsing_inv_det _ hν.1
  · rw [hG']
    exact hν.2.1 x

/-- The last join before the node `k_N` is `N`. -/
private theorem run_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) (N : ℕ) : lastJoin k (k N) = N := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk.le_apply, fun _ => le_rfl, fun j hj _ h => ?_⟩
  exact absurd (hk hj) (not_lt.2 h)

/-- The distances to the sites are an admissible family `𝓕` with `C_F = 2`. -/
private theorem run_fam (l : ℕ) [NeZero l] :
    FamOK (Finset.univ.image fun x z : Site l => (torusDist x z : ℝ)) 2 := by
  refine ⟨fun F hF => ?_, by simp [distFam, Set.image_univ], ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hF
    refine ⟨fun z => Nat.cast_nonneg _, fun a b => ?_⟩
    have h1 : (torusDist x b : ℝ) ≤ torusDist x a + torusDist a b := by
      exact_mod_cast transferSquares_torusDist_triangle x a b
    have h2 : (torusDist x a : ℝ) ≤ torusDist x b + torusDist a b := by
      rw [transferSquares_torusDist_comm a b]
      exact_mod_cast transferSquares_torusDist_triangle x b a
    exact abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  · rw [Real.rpow_two, sq]
    exact_mod_cast Finset.card_image_le.trans_eq (by simp [ZMod.card])

/-- Powers of the logarithm against a power. -/
private theorem run_log (C : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in Filter.atTop, C * (2 + Real.log x) ^ n ≤ x ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).bound
    (c := (|C| * 2 ^ n + 1)⁻¹) (by positivity)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 2,
    Filter.eventually_ge_atTop (0 : ℝ)]
    with x hx h2 h0
  have hl0 : 0 ≤ Real.log x := le_trans zero_le_two h2
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl0 n),
    Real.norm_of_nonneg (Real.rpow_nonneg h0 _), inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  refine le_trans ?_ hx
  have h3 : (2 + Real.log x) ^ n ≤ 2 ^ n * Real.log x ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have h4 : C * (2 + Real.log x) ^ n ≤ |C| * (2 ^ n * Real.log x ^ n) :=
    mul_le_mul (le_abs_self C) h3 (pow_nonneg (by linarith) n) (abs_nonneg _)
  refine h4.trans ?_
  have h5 : 0 ≤ Real.log x ^ n := pow_nonneg hl0 n
  have e : Real.log x ^ n * (|C| * 2 ^ n + 1) =
      |C| * (2 ^ n * Real.log x ^ n) + Real.log x ^ n := by ring
  rw [e]
  linarith

/-- The field in the units of `Y_o`: a field near `a`, divided by a factor near `1`, is near every
`w` near `a`. -/
private theorem run_field {ν a w : ℂ} {Δ ε q A r : ℝ} (hν : ‖ν - a‖ ≤ Δ) (hw : ‖w - a‖ ≤ ε)
    (ha : ‖a‖ ≤ A) (hr : |r - 1| ≤ q) (hr9 : 9 / 10 ≤ r) (hΔ : Δ ≤ 1) :
    ‖ν / (r : ℂ) - w‖ ≤ Δ + ε + 2 * (A + 1) * q := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hq : 0 ≤ q := (abs_nonneg _).trans hr
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  have hν' : ‖ν‖ ≤ A + 1 := by
    have := norm_add_le (ν - a) a
    rw [sub_add_cancel] at this
    linarith
  have e : ν / (r : ℂ) - w = (ν - a) + (a - w) + ν * (((1 - r) / r : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  have h1 : ‖ν * (((1 - r) / r : ℝ) : ℂ)‖ ≤ (A + 1) * (2 * q) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_sub_comm 1 r,
      abs_of_pos (by linarith : 0 < r)]
    refine mul_le_mul hν' ?_ (by positivity) (by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hν ((norm_sub_rev a w).trans_le hw))) h1).trans (le_of_eq (by ring)))

set_option maxHeartbeats 1000000 in
-- one elaboration of the state identity, the sizes and the bounds of the terminal matrix
/-- **The terminal state of the transition run is a primary output** in the units of `Y_o`: from the
corrections of the joins, the lines (14.2) [wa:ordinary] at the last join, the moments `J_{m'}` and
the lines (14.4) [wa:terminal], with `Y` between a constant and `𝔪^{0.1}`. The form constants
depend on `C_g` and on a bound of `C_{60}` only. -/
private theorem run_out (Cgp J60 : ℝ) (hCgp : 0 < Cgp) :
    ∃ am ap : ℝ, 0 < am ∧ am ≤ ap ∧
    ∀ {n : ℕ} (F : Fr n) (l : ℕ) [NeZero l] {κ' : Type} (h : Hist l n κ') (Yo : ℝ) (w : ℂ)
      (A B CP C Δ Cc M δ η cY Cν : ℝ) (Mo Mo' : ℕ) (Cm Cv : ℕ → ℝ),
    let d₀ : RespData l := clData F.E (1 / F.𝔪) F.m.im (0, 0) (fun _ => F.m)
    10000 ≤ F.𝔪 → F.𝔪 ≤ M → 0 < cY → cY ≤ F.m.im → 30 * F.m.im ≤ F.𝔪 ^ (0.1 : ℝ) →
    F.m.im ≤ M → ‖F.m‖ ≤ Cν * F.m.im → 1 ≤ Cν → (cY ^ 3)⁻¹ ≤ F.𝔪 → 1 < F.𝔟 → 0 < η → η ≤ δ →
    η ≤ 1 / 2 → Δ ≤ η / 2 → F.𝔟 ^ (-(dExp / 10000)) ≤ δ →
    (1 + 2 * (Cν + 1) / cY) * 2 / η ≤ F.𝔪 → Even l → F.𝔪 ^ 32 ≤ (l : ℝ) → |F.E| ≤ 4 →
    F.Near Yo w → StrictMono F.k → (F.N : ℝ) ≤ M →
    gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪 →
    dExp * Real.log F.𝔟 ≤ gridTime F.g (F.k F.N) →
    (∀ j ≤ F.N, Cc / Real.sqrt (F.bet j / F.K) ≤ M ^ 33) →
    (∀ (d : RespData l) (s : ℝ), dExp * Real.log F.𝔟 ≤ s → d.h = d₀.h * Real.exp (-s) →
      LoewnerLe ((1 / 2 : ℝ) • refL d₀.Lap d₀.h s) d.Lap → LocalPoinc d Cgp) →
    LoewnerLe 0 (refL d₀.Lap (d₀.β / d₀.m) (60 * Real.log F.𝔪)) →
    Mo ≤ Mo' → 60 ≤ Mo' → Cm 60 ≤ J60 →
    (∀ j ≤ F.N, h.lift.AllowedAt' F.dl j (ptOf h.G) (h.pre F j) ∧
      CellGeom (h.pre F j) (h.c.cell j) Cc ∧
      (∀ x, ‖(h.pre F j).ν x - F.m / (F.m.im : ℂ)‖ ≤ Δ) ∧
      OpNormLe (h.pre F j).G⁻¹ (F.𝔟 ^ dExp)) →
    (∀ x, |gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G) x| ≤ 1) →
    Ordinary (h.dat F (F.k F.N)) d₀ (d₀.β / d₀.m) (gridTime F.g (F.k F.N)) F.m F.𝔟
      (Real.log F.𝔪) A B CP C Δ →
    (∀ b, b ≤ Mo' → (h.dat F (F.k F.N)).J b ≤ Cm b) →
    (∀ v, v ≤ Mo' → TerminalEnd (h.dat F (F.k F.N)) v (Cv v)) →
    PrimOut (M ^ 100) (F.Ko Yo) (F.bo Yo) w δ CP Mo (fun b => 2 * 2 ^ b * Cm b)
      (fun v => 16 * 2 ^ v * Cv v) am ap (refMat Yo F h.c () h.G) := by
  obtain ⟨am, ap, ham, hap, hprim⟩ := centralPrim_out Cgp J60 hCgp
  refine ⟨am, ap, ham, hap, ?_⟩
  intro n F l _ κ' h Yo w A B CP C Δ Cc M δ η cY Cν Mo Mo' Cm Cv d₀ h𝔪4 h𝔪M hcY hcYY hYb hYM hmC
    hCν hcY3 h𝔟1 hη0 hηδ hη2 hΔη h𝔟δ hKη hev hl32 hE4 hN hk hNM hsN hs0 hrows hlp0 hpsd hMo
    hMo60 hC60 hinc hX1 hord hJ hTerm
  have h𝔪1 : (1 : ℝ) ≤ F.𝔪 := by linarith
  have h𝔪0 : 0 < F.𝔪 := by linarith
  have hM1 : 1 ≤ M := h𝔪1.trans h𝔪M
  have hY : 0 < F.m.im := hcY.trans_le hcYY
  -- the powers of `Y`
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = F.𝔪 ^ (0.1 : ℝ) := ⟨_, rfl⟩
  rw [← hp] at hYb
  have hp10 : p ^ 10 = F.𝔪 := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    norm_num
  have hp1 : 6 / 5 ≤ p := by
    by_contra hc
    have h1 := pow_le_pow_left₀ (hp ▸ Real.rpow_nonneg h𝔪0.le _) (not_le.1 hc).le 10
    rw [hp10] at h1
    norm_num at h1
    linarith
  have hp0 : 0 < p := by linarith
  have hY3 : F.m.im ^ 3 ≤ F.𝔪 := by
    refine (pow_le_pow_left₀ hY.le (by linarith : F.m.im ≤ p) 3).trans ?_
    rw [← hp10]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hY2 : 1000 * F.m.im ^ 2 ≤ F.𝔪 := by
    have h1 := pow_le_pow_left₀ hY.le (by linarith : F.m.im ≤ p / 30) 2
    have h2 : 2 ≤ p ^ 8 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp1 8)
    have h3 : 2 * p ^ 2 ≤ p ^ 10 := by
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg p)
      linear_combination this
    nlinarith [sq_nonneg p]
  have hΔ4 : Δ ≤ 1 / 4 := by linarith
  have hw1 : (F.m / (F.m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have hlog1 : 1 ≤ Real.log F.𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    linarith [Real.exp_one_lt_d9]
  -- the scale `Y_o`
  obtain ⟨hw, hYY, hwm⟩ := hN
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = F.𝔪 ^ (-(10 : ℝ)) := ⟨_, rfl⟩
  rw [← hε] at hYY hwm
  have hε0 : 0 ≤ ε := hε ▸ Real.rpow_nonneg h𝔪0.le _
  have hε1 : ε ≤ F.𝔪⁻¹ := by
    rw [hε, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 2 * (Cν + 1) / cY := ⟨_, rfl⟩
  have hK4 : 4 / cY ≤ K := by
    have h1 : 4 / cY ≤ 2 * (Cν + 1) / cY := div_le_div_of_nonneg_right (by linarith) hcY.le
    linarith
  have hK0 : 0 < K := lt_of_lt_of_le (div_pos (by norm_num) hcY) hK4
  have hεK : ε * K ≤ η / 2 := by
    rw [← hK, div_le_iff₀ hη0] at hKη
    refine (mul_le_mul_of_nonneg_right hε1 hK0.le).trans ?_
    rw [inv_mul_le_iff₀ h𝔪0]
    linarith
  have hεc : ε / cY ≤ 1 / 16 := by
    have h1 := (mul_le_mul_of_nonneg_left hK4 hε0).trans hεK
    have e : ε * (4 / cY) = 4 * (ε / cY) := by ring
    rw [e] at h1
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Yo / F.m.im := ⟨_, rfl⟩
  have hrY : r * F.m.im = Yo := by
    rw [hr]
    field_simp
  have hr1 : |r - 1| ≤ ε / cY := by
    have h1 : r - 1 = (Yo - F.m.im) / F.m.im := by
      rw [hr]
      field_simp
    rw [h1, abs_div, abs_of_pos hY]
    exact div_le_div₀ hε0 hYY hcY hcYY
  have hr2 := abs_le.1 hr1
  have hr9 : 9 / 10 ≤ r := by linarith [hr2.1]
  have hr11 : r ≤ 11 / 10 := by linarith [hr2.2]
  have hr0 : 0 < r := by linarith
  -- the state identity
  set Hp := Anderson2D.Regrade.scaledHam F.E F.m.im h.lift (ptOf h.G) (F.N + 1)
    (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G)) with hHp
  set β := F.m.im ^ 2 * remVar (1 / F.𝔪) (60 * Real.log F.𝔪) with hβ
  have hk0N : F.k 0 ≤ F.k F.N := hk.monotone (Nat.zero_le _)
  obtain ⟨ν, hdeq⟩ : ∃ ν : Site l → ℂ, h.dat F (F.k F.N) =
      Host.resp (F.𝔪 / F.m.im) β Hp (fun x => ν x / (F.m.im : ℂ)) := by
    refine ⟨(stageRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
      (ptOf h.G) (F.k F.N)).getD 0, ?_⟩
    have h1 : h.dat F (F.k F.N) =
        baseData (stageBaseE F.m.im (stageCorrE' h.lift) (ptOf h.G) (F.N + 1)) F.E (1 / F.𝔪)
          F.m.im (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G), 60 * Real.log F.𝔪)
          ((stageRootE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
            (ptOf h.G) (F.k F.N)).getD 0) := by
      change stageDataE F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (stageCorrE' h.lift) F.k
        (ptOf h.G) (F.k F.N) = _
      rw [stageDataE, ite_eq_right (not_lt.2 hk0N), run_lastJoin hk F.N, hsN]
    rw [h1, run_state _ F.E F.𝔪 F.m.im _ h𝔪0.ne' hY.ne']
    rfl
  have hroot : RootState (h.dat F (F.k F.N)) := by
    rcases prop_asm_data_state F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
      (fun j ω => stageCorrE'_isSymm h.lift j ω) hk h𝔪0 hY h𝔟1 (ptOf h.G) hk0N with h1 | h1
    · exact h1.2
    · exfalso
      have h2 := (hord.1 0).trans hΔ4
      have h3 : (h.dat F (F.k F.N)).ν 0 = 0 := by
        rw [show (h.dat F (F.k F.N)).ν = 0 from h1.2]
        rfl
      have h4 := (Complex.abs_im_le_norm _).trans h2
      rw [h3, Complex.sub_im, hw1] at h4
      norm_num at h4
  rw [hsN] at hord hs0
  rw [hdeq] at hord hJ hTerm hroot
  set νp : Site l → ℂ := fun x => ν x / (F.m.im : ℂ) with hνp
  have hprt := run_root hroot
  have hfield : ∀ x, ‖νp x - F.m / (F.m.im : ℂ)‖ ≤ Δ := hord.1
  -- the sizes of `K` and `β`
  have hexp : Real.exp (-(60 * Real.log F.𝔪)) = (F.𝔪 ^ 60)⁻¹ := by
    rw [Real.exp_neg, show (60 : ℝ) * Real.log F.𝔪 = ((60 : ℕ) : ℝ) * Real.log F.𝔪 by norm_num,
      Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have hβe : β = F.m.im ^ 2 / F.𝔪 ^ 61 := by
    rw [hβ, remVar, hexp]
    field_simp
  have hβ0 : 0 < β := by
    rw [hβe]
    positivity
  have hKe : F.𝔪 / F.m.im / β = F.𝔪 ^ 62 / F.m.im ^ 3 := by
    rw [hβe]
    field_simp
  have hKβ : 4 ≤ F.𝔪 / F.m.im / β := by
    rw [hKe, le_div_iff₀ (by positivity)]
    have h1 : F.𝔪 ^ 2 ≤ F.𝔪 ^ 62 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    nlinarith
  have hKl : 2 * Real.sqrt (F.𝔪 / F.m.im / β) ≤ l := by
    have h1 : F.𝔪 / F.m.im / β ≤ (F.𝔪 ^ 32 / 2) ^ 2 := by
      rw [hKe, div_le_iff₀ (by positivity)]
      have h2 : cY ^ 3 ≤ F.m.im ^ 3 := pow_le_pow_left₀ hcY.le hcYY 3
      have h3 : 1 ≤ F.𝔪 * F.m.im ^ 3 := by
        have h4 := mul_le_mul_of_nonneg_right hcY3 (pow_nonneg hcY.le 3)
        rw [inv_mul_cancel₀ (pow_pos hcY 3).ne'] at h4
        exact h4.trans (mul_le_mul_of_nonneg_left h2 h𝔪0.le)
      have h4 : 1 ≤ F.𝔪 ^ 2 / 4 * F.m.im ^ 3 := by nlinarith
      calc F.𝔪 ^ 62 = F.𝔪 ^ 62 * 1 := (mul_one _).symm
        _ ≤ F.𝔪 ^ 62 * (F.𝔪 ^ 2 / 4 * F.m.im ^ 3) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (F.𝔪 ^ 32 / 2) ^ 2 * F.m.im ^ 3 := by ring
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    linarith
  -- the comparison of the local form
  have hyt : ∀ x, 1 / 2 ≤ (νp x).im ∧ (νp x).im ≤ 3 / 2 := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans ((hfield x).trans hΔ4)
    rw [Complex.sub_im, hw1, abs_le] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hlp : LocalPoinc (Host.resp (F.𝔪 / F.m.im) β Hp νp) Cgp := by
    refine hlp0 _ (60 * Real.log F.𝔪) hs0 ?_ fun f => ?_
    · change β / (F.𝔪 / F.m.im) =
        F.m.im ^ 2 * remVar (1 / F.𝔪) 0 / (1 / (1 / F.𝔪 * F.m.im)) * _
      rw [hβ, remVar, remVar, neg_zero, Real.exp_zero]
      field_simp
    · refine le_trans ?_ (hord.2.1 f)
      have h6 := hpsd f
      rw [zero_mulVec, dotProduct_zero] at h6
      rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) h6
  -- the passive diagonals and the gap
  have hpass : ∀ μ : ℝ, 1 ≤ μ → ∀ x,
      (passiveN (Host.resp (F.𝔪 / F.m.im) β Hp νp).C μ x x).re ≤
        CP * (F.𝔪 / F.m.im * (Host.resp (F.𝔪 / F.m.im) β Hp νp).mass x) := fun μ hμ x => by
    refine (div_le_iff₀ (mul_pos (by positivity) ?_)).1 (hord.2.2.2.2.2.2.2.2.2.1 μ hμ x)
    change 0 < β / (F.𝔪 / F.m.im) * (νp x).im ^ 2
    have := (hyt x).1
    have h2 : 0 < (νp x).im := by linarith
    positivity
  have hgapQ : OpNormLe (analyticQ (Host.resp (F.𝔪 / F.m.im) β Hp νp).G
      (Host.resp (F.𝔪 / F.m.im) β Hp νp).β) δ :=
    lateSteps_opNormLe_mono hord.2.2.2.1 (Real.rpow_nonneg (by linarith) _) h𝔟δ
  -- the range and the rows
  have hβj : ∀ j ≤ F.N, 0 < (h.pre F j).β ∧ (h.pre F j).β ≤ 1 / 1000 := fun j _ => by
    change 0 < F.m.im ^ 2 * (1 / F.𝔪 * Real.exp (-gridTime F.g (F.k j))) ∧
      F.m.im ^ 2 * (1 / F.𝔪 * Real.exp (-gridTime F.g (F.k j))) ≤ 1 / 1000
    have hs0 : 0 ≤ gridTime F.g (F.k j) := by
      unfold gridTime
      rw [← F.g.time_zero]
      exact F.g.strictMono.monotone (Fin.zero_le _)
    have h1 : Real.exp (-gridTime F.g (F.k j)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    refine ⟨by positivity, ?_⟩
    rw [← mul_assoc]
    refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
    rw [mul_one_div, div_le_iff₀ h𝔪0]
    linarith
  have hcor : ∀ j ≤ F.N, (∀ x z, |stageCorrE' h.lift j (ptOf h.G) x z| ≤ 1) ∧
      ∀ x z, stageCorrE' h.lift j (ptOf h.G) x z ≠ 0 → (torusDist x z : ℝ) ≤ M ^ 33 := by
    intro j hj
    obtain ⟨a1, a2, a3, a4⟩ := hinc j hj
    have hy : ∀ x, (2 : ℝ)⁻¹ ≤ (h.pre F j).y x ∧ (h.pre F j).y x ≤ 2 := fun x => by
      have h1 := (Complex.abs_im_le_norm _).trans ((a3 x).trans hΔ4)
      rw [Complex.sub_im, hw1, abs_le] at h1
      change (2 : ℝ)⁻¹ ≤ ((h.pre F j).ν x).im ∧ ((h.pre F j).ν x).im ≤ 2
      constructor <;> linarith [h1.1, h1.2]
    obtain ⟨b1, b2⟩ := hβj j hj
    obtain ⟨c1, c2⟩ := run_correction h.lift j (ptOf h.G) (h.pre F j) F.𝔟 2 Cc h𝔟1.le one_le_two b1
      (b2.trans (by norm_num))
      (stagePreE_realL_isSymm F.E F.𝔪 F.𝔟 _ F.m F.g _ F.k (stageCorrE'_isSymm h.lift) (ptOf h.G) j)
      a1 a2 hy a4 (by
        have h1 : (2 : ℝ) ^ (1.735 : ℝ) ≤ 4 := by
          calc (2 : ℝ) ^ (1.735 : ℝ) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
            _ = 4 := by norm_num
        have h2 : (h.pre F j).β ^ (0.265 : ℝ) ≤ 1 / 5.2 := by
          calc (h.pre F j).β ^ (0.265 : ℝ) ≤ (1 / 1000 : ℝ) ^ (0.265 : ℝ) :=
                Real.rpow_le_rpow b1.le b2 (by norm_num)
            _ ≤ (1 / 1000 : ℝ) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
            _ ≤ ((1 / 5.2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            _ = 1 / 5.2 := by
                rw [← Real.rpow_mul (by norm_num)]
                norm_num
        have h3 : 0 ≤ (h.pre F j).β ^ (0.265 : ℝ) := Real.rpow_nonneg b1.le _
        have h4 : (0 : ℝ) ≤ 2 ^ (1.735 : ℝ) := by positivity
        nlinarith [mul_le_mul h1 h2 h3 (by norm_num)])
    refine ⟨c1, fun x z hxz => (c2 x z hxz).trans ?_⟩
    have e : (h.pre F j).h = F.bet j / F.K := by
      change F.m.im ^ 2 * remVar (1 / F.𝔪) (gridTime F.g (F.k j)) / (1 / (1 / F.𝔪 * F.m.im)) =
        F.m.im ^ 2 * remVar (1 / F.𝔪) (gridTime F.g (F.k j)) / (F.𝔪 / F.m.im)
      congr 1
      field_simp
    rw [e]
    exact hrows j hj
  obtain ⟨i1, i2, i3⟩ := run_installed F.E F.m.im hY h.lift (ptOf h.G) (F.N + 1)
    (gridX F.g (1 / F.𝔪) (F.k F.N) (ptOf h.G)) (one_le_pow₀ hM1 : 1 ≤ M ^ 33) hE4 hX1
    (fun i hi => (hcor i (Nat.lt_succ_iff.1 hi)).1) (fun i hi => (hcor i (Nat.lt_succ_iff.1 hi)).2)
  rw [← hHp] at i1 i2 i3
  have hrange : Host.RangeLe ((r : ℂ) • Hp) (M ^ 100) := fun x z hxz => by
    rw [Matrix.smul_apply, i2 x z (lt_of_le_of_lt (pow_le_pow_right₀ hM1 (by norm_num)) hxz),
      smul_zero]
  have hrow : Host.RowSumLe ((r : ℂ) • Hp) (M ^ 100) := fun x => by
    have h1 : ∑ z, ‖((r : ℂ) • Hp) x z‖ = r * ∑ z, ‖Hp x z‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [h1]
    have hM4 : 10000 ≤ M := h𝔪4.trans h𝔪M
    have h2 : (9 * F.m.im + ((F.N + 1 : ℕ) : ℝ) * (2 * M ^ 33 + 1) ^ 2) ≤ 27 * M ^ 67 := by
      have g1 : (1 : ℝ) ≤ M ^ 33 := one_le_pow₀ hM1
      have g2 : (2 * M ^ 33 + 1) ^ 2 ≤ (3 * M ^ 33) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have g3 : ((F.N + 1 : ℕ) : ℝ) ≤ 2 * M := by
        push_cast
        linarith
      have g4 : M ≤ M ^ 67 := le_self_pow₀ hM1 (by norm_num)
      have g5 := mul_le_mul g3 g2 (by positivity) (by linarith)
      have g6 : 2 * M * (3 * M ^ 33) ^ 2 = 18 * M ^ 67 := by ring
      linarith
    calc r * ∑ z, ‖Hp x z‖ ≤ 2 * (27 * M ^ 67) :=
          mul_le_mul (by linarith) ((i3 x).trans h2)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
      _ ≤ M * M ^ 67 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < M) 67]
      _ = M ^ 68 := by ring
      _ ≤ M ^ 100 := pow_le_pow_right₀ hM1 (by norm_num)
  -- the field in the units of `Y_o`
  have hmν : ‖F.m / (F.m.im : ℂ)‖ ≤ Cν := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY]
    exact hmC
  have hfld : ∀ x, ‖νp x / (r : ℂ) - w‖ ≤ η := fun x => by
    have h1 := run_field (hfield x) hwm hmν hr1 hr9 (by linarith)
    have e : Δ + ε + 2 * (Cν + 1) * (ε / cY) = Δ + ε * K := by
      rw [hK]
      ring
    linarith
  have hfin := hprim l (F.𝔪 / F.m.im) β Hp νp r w δ CP (M ^ 100) Mo Mo' Cm Cv hr9 hr11 i1 hprt
    hroot hKβ hKl hw (fun x => (hfld x).trans hηδ) (fun x => (hfld x).trans hη2) hgapQ hJ hMo hMo60
    hC60 hTerm hlp hpass hrange hrow
  have e1 : F.𝔪 / F.m.im / r = F.Ko Yo := by
    unfold Fr.Ko
    rw [← hrY]
    field_simp
  have e2 : r ^ 2 * β = F.bo Yo := by
    unfold Fr.bo
    rw [← hrY, hβ]
    ring
  have e3 : (r : ℂ) • Hp = refMat Yo F h.c () h.G := by
    rw [hHp, scaledHam, smul_smul, ← Complex.ofReal_mul, hrY]
    rfl
  rwa [e1, e2, e3] at hfin

/-! ### The run

`primAt_transition` (§28.4): from the two set families of (21.2) [tr:sets] on one run of
Proposition 16 [tw:warm], the primary runs on every square of a frame in the window (19.1)
[ts:range], with the lines `TrCopy`, the set bounds at both bases and `MetOK` at every incoming
state, and the terminal root with the spatial and form bounds. The constants precede `B₀, D_*`
and `δ`. -/

/-- The histories that reach a stage are start histories. -/
private theorem run_reached_start {Ω : Type*} (S : Set Ω) (T : ℕ → Set Ω) (j : ℕ) :
    stageReached S T j ⊆ S := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih => exact Set.inter_subset_left.trans ih

/-- A history reached with the tests `A ∩ B` is reached with the tests `A` and has passed `B`. -/
private theorem run_reached_inter {Ω : Type*} (S : Set Ω) (A B : ℕ → Set Ω) (j : ℕ) (ω : Ω)
    (h : ω ∈ stageReached S (fun j => A j ∩ B j) j) :
    ω ∈ stageReached S A j ∧ ∀ j' < j, ω ∈ B j' := by
  induction j with
  | zero => exact ⟨h, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := ih h1
    refine ⟨⟨h4, h2⟩, fun j' hj' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
    · exact h5 j' h
    · exact h ▸ h3

/-- (21.2) [tr:sets] is monotone in its constant. -/
private theorem run_sets_mono {d : RespData l} {B C₁ C₁' : ℝ} (hB : 1 ≤ B) (hC : C₁ ≤ C₁')
    (h : TrSets d B C₁) : TrSets d B C₁' := fun S w hw => by
  have hr : 0 ≤ trRho B (∑ x ∈ S, d.mass x) :=
    (Real.rpow_nonneg (by linarith) _).trans (trRho_floor hB).1
  have hw0 : 0 ≤ w := by linarith
  refine (h S w hw).trans ?_
  gcongr

/-- A power `𝔟^{−e}` in terms of the base mass when `𝔪 ≤ 𝔟^{10000}`. -/
private theorem run_base {𝔪 𝔟 e : ℝ} (h𝔪 : 0 < 𝔪) (h𝔟 : 0 < 𝔟) (h : 𝔪 ≤ 𝔟 ^ (10000 : ℝ))
    (he : 0 ≤ e) : 𝔟 ^ (-e) ≤ 𝔪 ^ (-(e / 10000)) := by
  have h1 : 𝔪 ^ (1 / 10000 : ℝ) ≤ 𝔟 := by
    have h2 := Real.rpow_le_rpow h𝔪.le h (by norm_num : (0 : ℝ) ≤ 1 / 10000)
    rw [← Real.rpow_mul h𝔟.le] at h2
    norm_num at h2 ⊢
    exact h2
  have h3 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h𝔪 _) h1 (neg_nonpos.2 he)
  rw [← Real.rpow_mul h𝔪.le] at h3
  refine h3.trans_eq (congrArg _ ?_)
  ring

/-- The start failure and the rejection at the base mass, in terms of `M ≤ 2𝔪`. -/
private theorem run_rate {DS M 𝔪 : ℝ} (hDS : 0 < DS) (hM : 2 ^ (DS + 3) ≤ M) (hM2 : M ≤ 2 * 𝔪) :
    4 * 𝔪 ^ (-(DS + 1)) ≤ M ^ (-DS) := by
  have hM0 : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hM
  have h1 : 𝔪 ^ (-(DS + 1)) ≤ (M / 2) ^ (-(DS + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h2 : (M / 2) ^ (-(DS + 1)) = M ^ (-DS) * M⁻¹ * 2 ^ (DS + 1) := by
    rw [Real.div_rpow hM0.le two_pos.le, Real.rpow_neg two_pos.le (DS + 1), div_inv_eq_mul,
      ← Real.rpow_neg_one M, ← Real.rpow_add hM0]
    congr 2
    ring
  have h3 : (4 : ℝ) * 2 ^ (DS + 1) = 2 ^ (DS + 3) := by
    rw [show DS + 3 = DS + 1 + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast two_ne_zero]
    ring
  have h4 : M⁻¹ * 2 ^ (DS + 3) ≤ 1 := by
    rw [inv_mul_le_iff₀ hM0, mul_one]
    exact hM
  have h5 : 0 ≤ M ^ (-DS) := Real.rpow_nonneg hM0.le _
  calc 4 * 𝔪 ^ (-(DS + 1)) ≤ 4 * (M ^ (-DS) * M⁻¹ * 2 ^ (DS + 1)) := by linarith
    _ = M ^ (-DS) * (M⁻¹ * (4 * 2 ^ (DS + 1))) := by ring
    _ ≤ M ^ (-DS) * 1 := by
        rw [h3]
        exact mul_le_mul_of_nonneg_left h4 h5
    _ = M ^ (-DS) := mul_one _

/-- The conditions on the base mass of the transition run hold for all large `𝔪`. -/
private theorem run_size {aS bS C ϑ δ η cY Cν B₀ : ℝ} (haS : 0 < aS) (hbS : 0 < bS) (hϑ : 0 < ϑ)
    (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop,
      10000 ≤ 𝔪 ∧ 61 * Real.log (2 * 𝔪) ≤ 𝔪 ^ (0.4 : ℝ) ∧
      30 * Real.log (2 * 𝔪) ^ 2 ≤ 𝔪 ^ (0.1 : ℝ) ∧ (cY ^ 3)⁻¹ ≤ 𝔪 ∧
      800 * Real.log 𝔪 ≤ 𝔪 ^ (1 / 2 : ℝ) ∧ 1 ≤ Real.log 𝔪 ∧
      2 / bS * Real.log (Real.log 𝔪) ≤ Real.log 𝔪 / 10 ∧ 1 ≤ aS * bS * Real.log 𝔪 ^ 2 ∧
      C ≤ Real.exp (aS * Real.log 𝔪 ^ 2 / 2) ∧ (1 + 2 * (Cν + 1) / cY) * 2 / η ≤ 𝔪 ∧
      2 ^ (B₀ + 1) ≤ 𝔪 ∧ 𝔪 ^ (-(ϑ / 10000)) ≤ η / 2 ∧
      𝔪 ^ (-(dExp / 10000 / 10000)) ≤ min δ (1 / 8) := by
  have hd0 : 0 < dExp := by norm_num [dExp]
  have hL := Real.tendsto_log_atTop
  have hll : ∀ᶠ y : ℝ in Filter.atTop, 2 / bS * Real.log y ≤ y / 10 := by
    filter_upwards [(Real.isLittleO_log_id_atTop.bound (c := bS / 20) (by positivity)),
      Filter.eventually_ge_atTop (1 : ℝ)] with y hy h1
    rw [id, Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (by linarith)] at hy
    refine (mul_le_mul_of_nonneg_left hy (div_nonneg two_pos.le hbS.le)).trans_eq ?_
    field_simp
    ring
  have hsm : ∀ e c : ℝ, 0 < e → 0 < c → ∀ᶠ 𝔪 : ℝ in Filter.atTop, 𝔪 ^ (-e) ≤ c :=
    fun e c he hc => (tendsto_rpow_neg_atTop he).eventually (eventually_le_nhds hc)
  filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ), run_log 61 1 (show (0 : ℝ) < 0.4 by
      norm_num), run_log 30 2 (show (0 : ℝ) < 0.1 by norm_num),
    Filter.eventually_ge_atTop ((cY ^ 3)⁻¹), run_log 800 1 (show (0 : ℝ) < 1 / 2 by norm_num),
    hL.eventually_ge_atTop 1, hL.eventually hll,
    hL.eventually_ge_atTop (max 1 (1 / (aS * bS))), hL.eventually_ge_atTop (max 1 (2 * C / aS)),
    Filter.eventually_ge_atTop ((1 + 2 * (Cν + 1) / cY) * 2 / η),
    Filter.eventually_ge_atTop ((2 : ℝ) ^ (B₀ + 1)),
    hsm (ϑ / 10000) (η / 2) (div_pos hϑ (by norm_num)) (half_pos hη),
    hsm (dExp / 10000 / 10000) (min δ (1 / 8)) (by positivity) (lt_min hδ (by norm_num))]
    with 𝔪 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h2m : Real.log (2 * 𝔪) ≤ 2 + Real.log 𝔪 := by
    rw [Real.log_mul two_ne_zero h𝔪0.ne']
    have := Real.log_two_lt_d9
    linarith
  have h2m0 : 0 ≤ Real.log (2 * 𝔪) := Real.log_nonneg (by linarith)
  rw [pow_one] at h2 h5
  refine ⟨h1, ?_, ?_, h4, ?_, h6, h7, ?_, ?_, h10, h11, h12, h13⟩
  · exact (mul_le_mul_of_nonneg_left h2m (by norm_num)).trans h2
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2m0 h2m 2) (by norm_num)).trans h3
  · exact (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)).trans h5
  · have ha := mul_pos haS hbS
    have e1 : 1 / (aS * bS) ≤ Real.log 𝔪 := (le_max_right _ _).trans h8
    rw [div_le_iff₀ ha] at e1
    have e2 : Real.log 𝔪 ≤ Real.log 𝔪 ^ 2 := le_self_pow₀ h6 two_ne_zero
    exact e1.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left e2 ha.le)
  · have e1 : 2 * C / aS ≤ Real.log 𝔪 := (le_max_right _ _).trans h9
    rw [div_le_iff₀ haS] at e1
    have e2 : Real.log 𝔪 ≤ Real.log 𝔪 ^ 2 := le_self_pow₀ h6 two_ne_zero
    have e3 := mul_le_mul_of_nonneg_left e2 haS.le
    have e4 := Real.add_one_le_exp (aS * Real.log 𝔪 ^ 2 / 2)
    linarith

set_option maxHeartbeats 1000000 in
-- one elaboration of the run, the incoming states and the terminal state
/-- The transition local run. -/
theorem primAt_transition (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (Cc : ℝ) (hCc : 0 < Cc)
    (h : TrSetsTwo κ Cc) (Mo : ℕ) :
    ∃ (CP CI Cb' CZ : ℝ) (Cb Cv : ℕ → ℝ) (am ap : ℝ), 0 < CP ∧ 0 < CZ ∧ 0 < am ∧ am ≤ ap ∧
      PrimAt (TsWindow κ) (MtT CP CI Cb' CZ) Cc Mo CP Cb Cv am ap := by
  obtain ⟨Bs, CP, Ca, ϑ₁, cg₁, -, hCP, -, -, -, H⟩ := h
  obtain ⟨Cm, Cv, Cx, H⟩ := H 10000 (by norm_num) (max Mo 60)
  obtain ⟨c₁, C₁', hc₁, hC₁', hts⟩ := ts_free κ hκ
  have hCg : (0 : ℝ) < 6400 / c₁ + 800 := add_pos (div_pos (by norm_num) hc₁) (by norm_num)
  obtain ⟨am, ap, ham, hap, hout⟩ := run_out (6400 / c₁ + 800) (Cm 60) hCg
  obtain ⟨cY, Cν, hcY, hCν, hWin⟩ := winOK_transition κ hκ
  refine ⟨CP, 4 / 3, 400, 20 * CP, fun b => 2 * 2 ^ b * Cm b, fun v => 16 * 2 ^ v * Cv v, am, ap,
    hCP, by positivity, ham, hap, fun aρ B₀ DS δ haρ hB₀ hDS hδ => ?_⟩
  obtain ⟨aS, bS, L₀s, haS, hbS, -, -, H⟩ := H (B₀ + 1) (DS + 1) aρ 2 (by linarith) (by linarith)
    haρ two_pos
  refine ⟨max L₀s 2, fun L₀ hL₀ => ?_⟩
  obtain ⟨jmax, ϑ, C, C₁, Csp, Ag, 𝔪₀, hϑ, hC₁, -, H⟩ := H L₀ (le_of_max_le_left hL₀)
  obtain ⟨CI₀, Cb₀, -, -, hI⟩ := tr_inputs CP (B₀ + 1) hCP (by linarith)
  obtain ⟨𝔪I, hI⟩ := hI 10000 ϑ (by norm_num) hϑ
  obtain ⟨𝔪t, ht⟩ := hts (B₀ + 1 + 1) 10000 (by linarith) (by norm_num)
  obtain ⟨𝔪P, hP⟩ := BorelJoinPoinc_localPoinc
    (twUnitFrame κ c₁ C₁' 0 (fun _ _ _ _ _ _ _ _ => 0)) hc₁ (twUnitFrame_base κ c₁ C₁' 0 _)
    (twUnitFrame_root κ c₁ C₁' 0 _ hc₁ hC₁') (twUnitFrame_symbol κ c₁ C₁' 0 _) 10000 (by norm_num)
  obtain ⟨𝔪E, hEx⟩ := centralExport_incr_tests (B₀ + 1) (DS + 1)
  obtain ⟨M₁, -, hWin⟩ := hWin aρ B₀ L₀ Cc (le_trans (by norm_num) (le_of_max_le_right hL₀))
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min δ (1 / 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ lt_min hδ (by norm_num)
  have hηδ : η ≤ δ := hη ▸ min_le_left _ _
  have hη2 : η ≤ 1 / 2 := hη ▸ min_le_right _ _
  obtain ⟨𝔪Z, hZ⟩ := Filter.eventually_atTop.1
    (run_size (C := C) (cY := cY) (Cν := Cν) (B₀ := B₀) haS hbS hϑ hδ hη0)
  refine ⟨(C₁, ϑ), Ag, max (max M₁ (2 ^ (DS + 3)))
    (2 * max (max (max 𝔪₀ 𝔪I) (max 𝔪t 𝔪P)) (max 𝔪E 𝔪Z)), hC₁, hϑ, ?_⟩
  intro θ hθ1 hθ2 hθ3 Ag' hAg M hM n F l _ hAt Yo w hN Ωs _ P _ κc
  simp only [max_le_iff] at hM
  obtain ⟨⟨hM₁, hMD⟩, hM𝔪⟩ := hM
  have hMm : max (max (max 𝔪₀ 𝔪I) (max 𝔪t 𝔪P)) (max 𝔪E 𝔪Z) ≤ F.𝔪 := by
    have h1 := hAt.2.1
    linarith
  simp only [max_le_iff] at hMm
  obtain ⟨⟨⟨h𝔪₀, h𝔪I⟩, h𝔪t, h𝔪P⟩, h𝔪E, h𝔪Z⟩ := hMm
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13⟩ := hZ F.𝔪 h𝔪Z
  obtain ⟨hOK, hrows, hYlog, hYM, hmC, hNlog, hNM, -⟩ := hWin M hM₁ Ag' F l hAt
  obtain ⟨h𝔪M, hM2, h𝔟0, h𝔟2, h𝔪𝔟, hρ, hev, hl1, hl2, hwin, hfree, hmesh, hdiv⟩ := hAt
  have h𝔪0 : 0 < F.𝔪 := by linarith
  have h𝔪1 : 1 ≤ F.𝔪 := by linarith
  have hM1 : 1 ≤ M := h𝔪1.trans h𝔪M
  have h𝔟1 : 1 < F.𝔟 := by
    by_contra hn
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 hn) (by norm_num : (0 : ℝ) ≤ 10000)
    linarith
  have hk : StrictMono F.k := hdiv.1
  have hcYY : cY ≤ F.m.im := hOK.2.2.2.1
  have hY : 0 < F.m.im := hcY.trans_le hcYY
  -- the sizes of `Y`, `l` and `N`
  have hlM : Real.log M ≤ Real.log (2 * F.𝔪) := Real.log_le_log (by linarith) hM2
  have hlM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hYb : 30 * F.m.im ≤ F.𝔪 ^ (0.1 : ℝ) :=
    (mul_le_mul_of_nonneg_left (hYlog.trans (pow_le_pow_left₀ hlM0 hlM 2)) (by norm_num)).trans z3
  have hY3 : F.m.im ^ 3 ≤ F.𝔪 := by
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = F.𝔪 ^ (0.1 : ℝ) := ⟨_, rfl⟩
    have hp10 : p ^ 10 = F.𝔪 := by
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      norm_num
    have hp1 : 1 ≤ p := hp ▸ Real.one_le_rpow h𝔪1 (by norm_num)
    rw [← hp] at hYb
    refine (pow_le_pow_left₀ hY.le (by linarith : F.m.im ≤ p) 3).trans ?_
    rw [← hp10]
    exact pow_le_pow_right₀ hp1 (by norm_num)
  have hY3' : F.𝔪⁻¹ ≤ F.m.im ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right z4 (pow_nonneg hcY.le 3)
    rw [inv_mul_cancel₀ (pow_pos hcY 3).ne'] at h1
    rw [inv_eq_one_div, div_le_iff₀ h𝔪0, mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcY.le hcYY 3) h𝔪0.le)
  have hl32 : F.𝔪 ^ 32 ≤ (l : ℝ) := (pow_le_pow_left₀ h𝔪0.le h𝔪M 32).trans hl1
  have hlB : (l : ℝ) ≤ F.𝔪 ^ (B₀ + 1 + 1) := by
    calc (l : ℝ) ≤ M ^ (B₀ + 1) := hl2
      _ ≤ (2 * F.𝔪) ^ (B₀ + 1) := Real.rpow_le_rpow (by linarith) hM2 (by linarith)
      _ = 2 ^ (B₀ + 1) * F.𝔪 ^ (B₀ + 1) := Real.mul_rpow two_pos.le h𝔪0.le
      _ ≤ F.𝔪 * F.𝔪 ^ (B₀ + 1) := mul_le_mul_of_nonneg_right z11 (Real.rpow_nonneg h𝔪0.le _)
      _ = F.𝔪 ^ (B₀ + 1 + 1) := by rw [Real.rpow_add_one h𝔪0.ne' (B₀ + 1), mul_comm]
  have hl7 : F.𝔪 ^ 7 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
  have hsN : gridTime F.g (F.k F.N) = 60 * Real.log F.𝔪 := hdiv.2.2.2.1
  have hs00 : gridTime F.g (F.k 0) = dExp * Real.log F.𝔟 := hdiv.2.2.1
  have htm : ∀ a b : ℕ, a ≤ b → gridTime F.g a ≤ gridTime F.g b := fun a b h =>
    stb_time_mono F.g h
  -- the free root
  have hTs : TsFree l F.𝔪 F.𝔟 F.E F.m c₁ C₁' :=
    (ht F.𝔪 F.𝔟 h𝔪t h𝔟0 h𝔟2 h𝔪𝔟 l hev hl7 hlB F.E hwin).2 F.m hfree
  have h13 : F.𝔪 ^ (1 / 3 : ℝ) ≤ F.𝔪 := TwUnitFrame_cube_root_le h𝔪1
  obtain ⟨cg, Cg, hcg, hgap⟩ := tsEvent_freeGap hc₁ h𝔪1 hY hTs.1
    (hTs.2 F.𝔪 h13 le_rfl F.m hfree).2.1
  have hpsd := lateSteps_refL_nonneg h𝔪0 hcg hfree hgap
    (s := 60 * Real.log F.𝔪) (by linarith)
  have hmesh' : F.g.MeshCond ((l : ℝ) ^ 2) Ag := by
    have hl1' : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ (le_trans (one_le_pow₀ h𝔪1) hl32)
    exact le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hl1' (by linarith))
  have hframe : TwFrame κ c₁ C₁' 10000 (B₀ + 1) L₀ Ag' F.𝔪 F.𝔟 l F.E F.m F.g F.N F.k :=
    ⟨h𝔟0, h𝔟2, h𝔪𝔟, hev, hl32, hlB, hwin, hfree, hTs, hmesh, hdiv⟩
  have hlp := hP (B₀ + 1) L₀ Ag' F.𝔪 F.𝔟 l F.E F.m n F.g F.N F.k h𝔪P hframe
  -- the run of Proposition 16 and the increment tests
  have hfam := run_fam l
  obtain ⟨Tests, hTc, hTw⟩ := H F.𝔪 F.𝔟 h𝔪₀ h𝔟0 h𝔟2 h𝔪𝔟 l hev hl32 hlB F.E hwin F.m hfree
    n Ωs P F.g hmesh' _ hfam.1 hfam.2.1 hfam.2.2 F.N F.k hdiv κc
  have hEx := hEx F.𝔪 h𝔪E l n Ωs P F.g F.k F.N hk hdiv.2.1 hlB (fun _ => True)
  obtain ⟨-, hEx⟩ := hEx
  obtain ⟨hEm, hEj⟩ := hEx (fun _ _ => 0) trivial
  set ρ : ℝ := ((l : ℝ) ^ 2) ^ (-aρ)
  set Fam : Finset (Site l → ℝ) := Finset.univ.image fun x z : Site l => (torusDist x z : ℝ)
  set Start := twStart' (Ωs := Ωs) F.E F.𝔪 F.𝔟 cg₁ ρ Ca ϑ₁ aS bS Csp jmax F.m F.g
    (Fam : Set (Site l → ℝ)) (F.k 0) ∩ startPot (Ωs := Ωs) F.𝔪 F.g (F.k 0)
  -- an empty class of corrections needs no run
  by_cases hex : ∃ c : StageCorr' l (GridSpace (Site l) n Ωs) κc, InClass F Cc c
  swap
  · have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    have : IsProbabilityMeasure (gridMeasure (ι := Site l) (n := n) (Ωs := Ωs) P) := by
      unfold gridMeasure; infer_instance
    refine ⟨Set.univ, fun _ _ => Set.univ, fun _ _ _ _ _ => Iff.rfl, MeasurableSet.univ, ?_,
      fun c hc => (hex ⟨c, hc⟩).elim⟩
    rw [probReal_univ]
    have := Real.rpow_nonneg (le_trans zero_le_one hM1) (-DS)
    linarith
  obtain ⟨c₀, hc₀⟩ := hex
  have hpre : ∀ (c : StageCorr' l (GridSpace (Site l) n Ωs) κc) (ω) (j),
      stagePre' F.E F.𝔪 F.𝔟 ρ F.m F.g c F.k ω j = (histOf c ω).pre F j :=
    fun c ω j => by rw [(hist_eval F c ω).1 j, hρ]
  have hdat : ∀ (c : StageCorr' l (GridSpace (Site l) n Ωs) κc) (ω) (i),
      stageData' F.E F.𝔪 F.𝔟 ρ F.m F.g c F.k ω i = (histOf c ω).dat F i :=
    fun c ω i => by rw [(hist_eval F c ω).2 i, hρ]
  have hrun := fun (c : StageCorr' l (GridSpace (Site l) n Ωs) κc) (hc : InClass F Cc c) =>
    hTw c hc.1 hc.2.1 (fun j ω hj => by rw [hpre]; exact hc.2.2.1 j ω hj)
      (fun j ω hj => by rw [hpre]; exact hc.2.2.2 j ω hj)
  obtain ⟨w1, w2, -⟩ := hrun c₀ hc₀
  have hrate := run_rate hDS ((le_max_right _ _).trans (max_le hM₁ hMD)) hM2
  have hrate0 : 0 ≤ F.𝔪 ^ (-(DS + 1)) := Real.rpow_nonneg h𝔪0.le _
  set I : ℕ → Set (GridSpace (Site l) n Ωs) := fun j =>
    if j < F.N then centralExport_incr F.𝔪 F.g F.k j else Set.univ
  have hIlt : ∀ j < F.N, I j = centralExport_incr F.𝔪 F.g F.k j := fun j hj => ite_eq_left hj
  refine ⟨Start, fun c j => Tests c j ∩ I j,
    fun c c' j ω h => and_congr (hTc c c' j ω h) Iff.rfl, w2, le_trans (by linarith) w1,
    fun c hc => ?_⟩
  obtain ⟨-, -, w3, w4, w5, w6⟩ := hrun c hc
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj ω hω => ?_⟩
  · change MeasurableSet[gridPast (F.k (j + 1))] (Tests c j ∩ I j)
    rw [hIlt j hj]
    exact (w3 j).inter (hEm j hj)
  · refine stb_jfb_mono ?_ (stb_jfb_le
      (r := 3 * F.𝔪 ^ (-(DS + 1)) + F.𝔪 ^ (-(DS + 1)) / 128) (by linarith)
      (stb_jfb_union (by positivity) (by positivity) (w4 j hj) (hEj j hj)))
    rintro ω ⟨h1, h2⟩
    by_cases h3 : ω ∈ centralExport_incr F.𝔪 F.g F.k j
    · refine Or.inl ⟨(run_reached_inter Start (Tests c) I j ω h1).1, fun h4 => h2 ⟨h4, ?_⟩⟩
      rw [hIlt j hj]
      exact h3
    · exact Or.inr h3
  -- the reached histories
  obtain ⟨h1, h2⟩ := run_reached_inter Start (Tests c) I j ω hω
  have hInc : ∀ j' < j, ω ∈ centralExport_incr F.𝔪 F.g F.k j' := fun j' hj' => by
    rw [← hIlt j' (lt_of_lt_of_le hj' hj)]
    exact h2 j' hj'
  have hωS : ω ∈ Start := run_reached_start _ _ _ h1
  obtain ⟨⟨-, hnod, hpres⟩, ⟨-, hlate⟩, hsets⟩ := w5 j hj ω h1
  -- the sizes of `𝔟`
  have hΔ : F.𝔟 ^ (-ϑ) ≤ η / 2 := (run_base h𝔪0 h𝔟0 h𝔪𝔟 hϑ.le).trans z12
  have hq : F.𝔟 ^ (-(dExp / 10000)) ≤ min δ (1 / 8) :=
    (run_base h𝔪0 h𝔟0 h𝔪𝔟 (by norm_num [dExp])).trans z13
  have hsle : ∀ j' ≤ F.N, 0 ≤ gridTime F.g (F.k j') ∧
      dExp * Real.log F.𝔟 ≤ gridTime F.g (F.k j') ∧
      gridTime F.g (F.k j') ≤ 60 * Real.log F.𝔪 := fun j' hj' =>
    ⟨stb_time_nonneg F.g _, hs00 ▸ htm _ _ (hk.monotone (Nat.zero_le _)),
      hsN ▸ htm _ _ (hk.monotone hj')⟩
  refine ⟨fun j' hj' => ?_, fun hjN => ?_⟩
  · -- the incoming state at join `j'`
    have hj'N : j' ≤ F.N := hj'.trans hj
    have hgood := (hpres j' hj').1
    have hL := hlate j' hj'
    have hS := hsets j' hj'
    rw [hpre] at hgood hL
    rw [hpre] at hS
    obtain ⟨hord, hTwB, hSF, -⟩ := hgood
    obtain ⟨d, hd⟩ : ∃ d : RespData l, d = (histOf c ω).pre F j' := ⟨_, rfl⟩
    rw [← hd] at hord hTwB hSF hL hS
    have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := fun x => by
      have := abs_le.1 ((hTwB.1 x).trans hΔ)
      constructor <;> linarith [this.1, this.2]
    have hroot : RootState d := by
      rw [hd]
      rcases prop_asm_pre_state F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
        (fun j ω' => stageCorrE'_isSymm (histOf c ω).lift j ω') hk h𝔪0 hY h𝔟1
        (ptOf (histOf c ω).G) j' with h3 | h3
      · exact h3.2.1
      · exfalso
        have h4 : d.y 0 = 0 := by
          rw [hd]
          change (((histOf c ω).pre F j').ν 0).im = 0
          rw [show ((histOf c ω).pre F j').ν = 0 from h3.2]
          rfl
        have h5 := (hy 0).1
        rw [h4] at h5
        norm_num at h5
    have em : d.m = F.K := by
      rw [hd]
      change 1 / (1 / F.𝔪 * F.m.im) = F.𝔪 / F.m.im
      field_simp
    have eβ : d.β = F.bet j' := by
      rw [hd]
      rfl
    obtain ⟨hs0, hs1, hs2⟩ := hsle j' hj'N
    have hdh : d.h = F.m.im ^ 3 * Real.exp (-gridTime F.g (F.k j')) / F.𝔪 ^ 2 := by
      change d.β / d.m = _
      rw [em, eβ]
      unfold Fr.bet Fr.K remVar
      field_simp
    have hexp1 : Real.exp (-gridTime F.g (F.k j')) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hh1 : d.h ≤ F.𝔪⁻¹ := by
      rw [hdh, div_le_iff₀ (by positivity)]
      have e : F.𝔪⁻¹ * F.𝔪 ^ 2 = F.𝔪 := by
        rw [sq, inv_mul_cancel_left₀ h𝔪0.ne']
      rw [e]
      exact (mul_le_of_le_one_right (by positivity) hexp1).trans hY3
    have hh2 : (F.𝔪 ^ 63)⁻¹ ≤ d.h := by
      have h3 : (F.𝔪 ^ 60)⁻¹ ≤ Real.exp (-gridTime F.g (F.k j')) := by
        have e : (F.𝔪 ^ 60)⁻¹ = Real.exp (-(60 * Real.log F.𝔪)) := by
          rw [Real.exp_neg,
            show (60 : ℝ) * Real.log F.𝔪 = ((60 : ℕ) : ℝ) * Real.log F.𝔪 by norm_num,
            Real.exp_natCast_mul, Real.exp_log h𝔪0]
        rw [e]
        exact Real.exp_le_exp.2 (by linarith)
      rw [hdh, le_div_iff₀ (by positivity)]
      have e : (F.𝔪 ^ 63)⁻¹ * F.𝔪 ^ 2 = F.𝔪⁻¹ * (F.𝔪 ^ 60)⁻¹ := by
        field_simp
      rw [e]
      exact mul_le_mul hY3' h3 (by positivity) (by positivity)
    have hd1 : 1 ≤ F.𝔟 ^ dExp := Real.one_le_rpow h𝔟1.le (by norm_num [dExp])
    have hR1 : 1 ≤ capLen F.𝔟 (dExp * Real.log F.𝔟) (gridTime F.g (F.k j')) := le_max_left _ _
    have hR2 : Real.log (capLen F.𝔟 (dExp * Real.log F.𝔟) (gridTime F.g (F.k j'))) ≤
        Real.log F.𝔪 / 10 := by
      have h3 : capLen F.𝔟 (dExp * Real.log F.𝔟) (gridTime F.g (F.k j')) ≤ F.𝔟 ^ dExp := by
        refine max_le hd1 (mul_le_of_le_one_right (by positivity) ?_)
        exact Real.exp_le_one_iff.2 (by linarith)
      have h4 := Real.log_le_log (lt_of_lt_of_le one_pos hR1) h3
      rw [Real.log_rpow h𝔟0] at h4
      have h5 : Real.log F.𝔟 ≤ 2 + Real.log F.𝔪 := by
        have h6 := Real.log_le_log h𝔟0 h𝔟2
        rw [Real.log_mul two_ne_zero h𝔪0.ne'] at h6
        have := Real.log_two_lt_d9
        linarith
      have h7 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ dExp by norm_num [dExp])
      have h8 : dExp * (2 + Real.log F.𝔪) ≤ Real.log F.𝔪 / 10 := by
        have h9 : dExp ≤ 1 / 100 := by norm_num [dExp]
        have h10 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ 2 + Real.log F.𝔪 by linarith)
        linarith
      linarith
    have hQ : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
      lateSteps_opNormLe_mono hord.2.2.2.1 (Real.rpow_nonneg h𝔟0.le _)
        (hq.trans ((min_le_right _ _).trans (by norm_num)))
    have hv := run_v d hroot hQ hy hSF haS hbS h𝔪1 z6 z5 z7 z8 z9 hh1 hh2 hR1 hR2
    have hin := run_inputs (hI F.𝔪 F.𝔟 h𝔪I h𝔟0 h𝔟2 h𝔪𝔟 l hlB _ _ _ _ F.m _ _ _ C hroot hord
      hTwB (twBflat_le_twB h𝔪0)) hroot hQ hv
    obtain ⟨-, -, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14⟩ := hin
    have hcell : CellGeom d (c.cell j') Cc := hd ▸ hc.2.2.2 j' ω hj'N
    have hpass : ∀ x : ℝ, 1 ≤ x → ∀ z, (passiveN d.C x z z).re ≤ CP * (d.m * d.mass z) :=
      fun x hx z => by
        have hm0 : 0 < d.mass z := by
          have h3 : 0 < d.y z := by linarith [(hy z).1]
          exact mul_pos (div_pos hroot.1 hroot.2.1) (pow_pos h3 2)
        exact (div_le_iff₀ (mul_pos hroot.2.1 hm0)).1 (hord.2.2.2.2.2.2.2.2.2.1 x hx z)
    have hβ1 : d.β ≤ 1 := by
      have h3 : F.m.im ^ 2 ≤ F.𝔪 := by
        have h4 : F.m.im ≤ F.𝔪 ^ (0.1 : ℝ) := by linarith
        refine (pow_le_pow_left₀ hY.le h4 2).trans ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
        exact (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)).trans_eq (Real.rpow_one _)
      rw [eβ]
      unfold Fr.bet remVar
      rw [← mul_assoc]
      refine (mul_le_of_le_one_right (by positivity) hexp1).trans ?_
      rw [mul_one_div, div_le_one h𝔪0]
      exact h3
    have hm : 1 + 2 * F.𝔟 ^ dExp ≤ d.m := by
      obtain ⟨p, hp⟩ : ∃ p : ℝ, p = F.𝔪 ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
      have hp2 : p ^ 2 = F.𝔪 := by
        rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
        norm_num
      have hp1 : 1 ≤ p := hp ▸ Real.one_le_rpow h𝔪1 (by norm_num)
      have h3 : F.𝔟 ^ dExp ≤ 2 * p := by
        refine (Real.rpow_le_rpow h𝔟0.le h𝔟2 (by norm_num [dExp])).trans ?_
        rw [Real.mul_rpow two_pos.le h𝔪0.le]
        refine mul_le_mul ?_ ?_ (Real.rpow_nonneg h𝔪0.le _) two_pos.le
        · exact (Real.rpow_le_rpow_of_exponent_le one_le_two
            (show dExp ≤ 1 by norm_num [dExp])).trans_eq (Real.rpow_one _)
        · exact hp ▸ Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [dExp])
      have h4 : 30 * F.m.im ≤ p :=
        hYb.trans (hp ▸ Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num))
      rw [em, Fr.K, le_div_iff₀ hY, ← hp2]
      have h5 := mul_le_mul_of_nonneg_right
        (show 1 + 2 * F.𝔟 ^ dExp ≤ 5 * p by linarith) hY.le
      have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ p by linarith)
      nlinarith
    have hmet : MetOK (20 * CP) d (c.cell j') :=
      run_met d _ hroot (fun x => ⟨(hy x).1, (hy x).2.trans (by norm_num)⟩) hβ1
        (Real.rpow_nonneg h𝔟0.le dExp) hL.2.1 hL.2.2.1 hm hCP.le hpass
    have ht5 : TrSets d F.𝔪 θ.1 := run_sets_mono h𝔪1 hθ1 hS.1
    have ht6 : TrSets d F.𝔟 θ.1 := run_sets_mono h𝔟1.le hθ1 hS.2
    change TrCopy ((histOf c ω).pre F j') (c.cell j') F.𝔪 F.𝔟 F.K (F.bet j') θ.1 CP (4 / 3) 400
        Cc θ.2 ∧ TrSets ((histOf c ω).pre F j') F.𝔟 θ.1 ∧
      MetOK (20 * CP) ((histOf c ω).pre F j') (c.cell j')
    rw [← hd]
    refine ⟨?_, ht6, hmet⟩
    unfold TrCopy
    rw [← em]
    exact ⟨rfl, eβ, t1, t2, t3, hcell, ht5,
      fun x => (t4 x).trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (neg_le_neg hθ3)), t5, t6,
      t7, t8, t9, t10, t11, t12, t13, t14⟩
  · -- the terminal state
    subst hjN
    have hk0N : F.k 0 ≤ F.k F.N := hk.monotone (Nat.zero_le _)
    obtain ⟨hordN, -, -, hlateN⟩ := hnod (F.k F.N) hk0N le_rfl
    have hJN := (hlateN (by rw [hsN]; linarith)).2
    have hTerm := (w6 ω h1).2
    rw [hdat] at hordN hJN hTerm
    have hX : ∀ x, |gridX F.g (1 / F.𝔪) (F.k F.N) ω x| ≤ 1 := fun x => by
      refine (centralExport_potential hωS.2 hk.monotone hInc hk0N le_rfl x).trans ?_
      rw [Real.rpow_neg h𝔪0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
      linarith
    have hinc : ∀ j' ≤ F.N, (histOf c ω).lift.AllowedAt' F.dl j' (ptOf (histOf c ω).G)
          ((histOf c ω).pre F j') ∧
        CellGeom ((histOf c ω).pre F j') ((histOf c ω).c.cell j') Cc ∧
        (∀ x, ‖((histOf c ω).pre F j').ν x - F.m / (F.m.im : ℂ)‖ ≤ F.𝔟 ^ (-ϑ)) ∧
        OpNormLe ((histOf c ω).pre F j').G⁻¹ (F.𝔟 ^ dExp) := fun j' hj' => by
      have hgood := (hpres j' hj').1
      have hL := hlate j' hj'
      rw [hpre] at hgood hL
      exact ⟨hc.2.2.1 j' ω hj', hc.2.2.2 j' ω hj', hgood.1.1, hL.2.2.1⟩
    exact hout F l (histOf c ω) Yo w _ _ CP C (F.𝔟 ^ (-ϑ)) Cc M δ η cY Cν Mo (max Mo 60) Cm Cv
      z1 h𝔪M hcY hcYY hYb hYM hmC hCν z4 h𝔟1 hη0 hηδ hη2 hΔ (hq.trans (min_le_left _ _)) z10 hev
      hl32 (hwin.2.trans (by linarith [hκ.1])) hN hk hNM hsN (hsle F.N le_rfl).2.1
      (fun j' hj' => (hrows j' hj').2.2.2.2) hlp hpsd (le_max_left _ _) (le_max_right _ _) le_rfl
      hinc hX hordN hJN hTerm


end Anderson2D.ShortPath
