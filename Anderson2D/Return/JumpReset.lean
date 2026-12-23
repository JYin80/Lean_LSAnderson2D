module

public import Anderson2D.Return.JumpDefsSigned
public import Anderson2D.Stage.Defs
public import Anderson2D.Stage.Interp

/-!
# The margins of a reset at a join

The margins of §15.3 [co:reset] for two positive solutions with the same `𝔪, β`: the measure
ratio, the first and second lines of (14.3), the terminal bounds (14.4) and the fourth-column
margin, from (15.3)–(15.5).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Basic facts on two states with the same `𝔪, β` -/

/-- The scale `h = β/𝔪` of two states with the same `𝔪, β` agrees. -/
private theorem jr_h_eq {d d' : RespData l} (hm : d'.m = d.m) (hβ : d'.β = d.β) : d'.h = d.h := by
  simp [RespData.h, hm, hβ]

/-- The mass `c_x = h y_x²` is positive for `h > 0` and `y_x > 0`. -/
private theorem jr_mass_pos {d : RespData l} (hh : 0 < d.h) {x : Site l} (hy : 0 < d.y x) :
    0 < d.mass x := by
  simp only [RespData.mass]
  positivity

/-- The mass `c_x = h y_x²` after the reset is the square of the ratio `y⁺/y` times `c_x`. -/
private theorem jr_mass_eq {d d' : RespData l} (hh : d'.h = d.h) {x : Site l} (hy : 0 < d.y x) :
    d'.mass x = (d'.y x / d.y x) ^ 2 * d.mass x := by
  simp only [RespData.mass, hh]
  field_simp

/-- A matrix with `C⁻¹ = L − i` and `L` real symmetric is invertible and symmetric. -/
private theorem jr_C_symm {d : RespData l}
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) : IsUnit d.C.det ∧ d.Cᵀ = d.C := by
  have hdet : IsUnit d.C.det := by
    by_contra hn
    rw [Matrix.nonsing_inv_apply_not_isUnit d.C hn] at hroot
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have := congrArg (fun M => (M x x).im) hroot
    simp at this
  refine ⟨hdet, ?_⟩
  have h1 : (d.Cᵀ)⁻¹ = d.C⁻¹ := by
    rw [← Matrix.transpose_nonsing_inv, hroot, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, ← Matrix.transpose_map, hL]
  have hdetT : IsUnit d.Cᵀ.det := by rwa [Matrix.det_transpose]
  calc d.Cᵀ = ((d.Cᵀ)⁻¹)⁻¹ := (Matrix.nonsing_inv_nonsing_inv _ hdetT).symm
    _ = (d.C⁻¹)⁻¹ := by rw [h1]
    _ = d.C := Matrix.nonsing_inv_nonsing_inv _ hdet

/-- `D_xz = |Y_x(z)|²/c_z` for a symmetric `C`, with `Y_x = Ce_x/√(𝔪c_x)`. -/
private theorem jr_D_eq {d : RespData l} (hm : 0 < d.m) (hs : d.Cᵀ = d.C) {x : Site l}
    (hx : 0 < d.mass x) (z : Site l) : d.D x z = ‖colY d x z‖ ^ 2 / d.mass z := by
  have hsym : d.C x z = d.C z x := by
    have := congrFun (congrFun hs x) z
    simpa [Matrix.transpose_apply] using this.symm
  have hmx : 0 < d.m * d.mass x := mul_pos hm hx
  simp only [RespData.D, colY, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hmx.le, hsym]
  field_simp

/-- `P_xz = |Y_x(z)|²`. -/
private theorem jr_P_eq {d : RespData l} (hm : 0 < d.m) (hs : d.Cᵀ = d.C) {x : Site l}
    (hx : 0 < d.mass x) {z : Site l} (hz : 0 < d.mass z) : d.P x z = ‖colY d x z‖ ^ 2 := by
  rw [RespData.P, jr_D_eq hm hs hx z]
  field_simp

/-- `c_z D_xz² = c_z⁻¹ |Y_x(z)|⁴`. -/
private theorem jr_late_term {d : RespData l} (hm : 0 < d.m) (hs : d.Cᵀ = d.C) {x : Site l}
    (hx : 0 < d.mass x) {z : Site l} (hz : 0 < d.mass z) :
    d.mass z * d.D x z ^ 2 = (d.mass z)⁻¹ * ‖colY d x z‖ ^ 4 := by
  rw [jr_D_eq hm hs hx z]
  field_simp

/-- The torus distance is symmetric. -/
private theorem jr_torusDist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  have h : ∀ a b : ZMod l, cyclicDist a b = cyclicDist b a := by
    intro a b
    have e : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := by
      intro a b
      rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
      split_ifs with h
      · simp [h]
      · rfl
    rw [e, e, ← neg_sub, ZMod.natAbs_valMinAbs_neg]
  rw [torusDist, torusDist, h x.1, h x.2]

/-! ### Weights of (15.5) -/

/-- The scaled distance from a site to a singleton is the distance to the point. -/
private theorem jr_rhoSet_single (d : RespData l) (z x : Site l) :
    rhoSet d z {x} = d.rho z x := by
  simp [rhoSet]

/-- The scaled distance to a set is nonnegative. -/
private theorem jr_rhoSet_nonneg (d : RespData l) (z : Site l)
    (I : Finset (Site l)) : 0 ≤ rhoSet d z I := by
  apply Real.sInf_nonneg
  rintro _ ⟨w, -, rfl⟩
  simp only [RespData.rho]
  positivity

/-- The scaled distance to a set depends on the state only through `h`. -/
private theorem jr_rhoSet_congr {d d' : RespData l} (hh : d'.h = d.h) (z : Site l)
    (I : Finset (Site l)) : rhoSet d' z I = rhoSet d z I := by
  simp [rhoSet, RespData.rho, hh]

/-- The weights of (15.5) depend on the state only through `h`. -/
private theorem jr_setWeight_congr {d d' : RespData l} (hh : d'.h = d.h) (q bS R : ℝ)
    (I : Finset (Site l)) : setWeight d' q bS R I = setWeight d q bS R I := by
  simp [setWeight, jr_rhoSet_congr hh]

/-- The conjugation weights of (14.3) depend on the state only through `h`. -/
private theorem jr_expWeight_congr {d d' : RespData l} (hh : d'.h = d.h) (aS bS R σ : ℝ)
    (F : Site l → ℝ) : expWeight d' aS bS R σ F = expWeight d aS bS R σ F := by
  simp [expWeight, hh]

/-- The weight `exp(q r^b)` is at least `1` for `q ≥ 0`. -/
private theorem jr_wt_ge_one (d : RespData l) {q bS R : ℝ} (hq : 0 ≤ q)
    (hR : 0 < R) (z : Site l) (I : Finset (Site l)) :
    1 ≤ Real.exp (q * (rhoSet d z I / R) ^ bS) := by
  apply Real.one_le_exp
  have := jr_rhoSet_nonneg d z I
  positivity

/-- The entries of `w_I v` are `exp(q r^b) v_z`. -/
private theorem jr_setWeight_norm (d : RespData l) (q bS R : ℝ) (I : Finset (Site l))
    (v : Site l → ℂ) (z : Site l) :
    ‖(setWeight d q bS R I *ᵥ v) z‖ = Real.exp (q * (rhoSet d z I / R) ^ bS) * ‖v z‖ := by
  rw [setWeight, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- The distance `ρ_xz` is symmetric. -/
private theorem jr_rho_comm (d : RespData l) (x z : Site l) : d.rho x z = d.rho z x := by
  simp [RespData.rho, jr_torusDist_comm x z]

/-! ### Counting-vector norms -/

/-- `‖u‖_{p,c} ≥ 0` for `c ≥ 0`. -/
private theorem jr_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (u : Site l → ℂ) :
    0 ≤ wNorm p c u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- `‖u‖_{2,c} = (Σ|u_a|²)^{1/2}`. -/
private theorem jr_wNorm_two (c : Site l → ℝ) (u : Site l → ℂ) :
    wNorm 2 c u = Real.sqrt (∑ a, ‖u a‖ ^ 2) := by
  simp only [wNorm]
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  norm_num [Real.rpow_two]

/-- The norm `‖u‖_{p,c}` as an `ℓ^p` norm of `c^{1/p − 1/2}|u|`. -/
private theorem jr_wNorm_eq_lp {p : ℝ} (hp : 0 < p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (u : Site l → ℂ) :
    wNorm p c u = (∑ a, (c a ^ (1 / p - 1 / 2) * ‖u a‖) ^ p) ^ (1 / p) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
  congr 2
  field_simp

/-- Comparison of two counting-vector norms: a pointwise bound of the normalized entries. -/
private theorem jr_wNorm_le {p : ℝ} (hp : 0 < p) {c c' : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (hc' : ∀ a, 0 < c' a) {K : ℝ} (hK : 0 ≤ K) {u v : Site l → ℂ}
    (h : ∀ a, c' a ^ (1 / p - 1 / 2) * ‖u a‖ ≤ K * (c a ^ (1 / p - 1 / 2) * ‖v a‖)) :
    wNorm p c' u ≤ K * wNorm p c v := by
  rw [jr_wNorm_eq_lp hp hc' u, jr_wNorm_eq_lp hp hc v]
  have hS : 0 ≤ ∑ a, (c a ^ (1 / p - 1 / 2) * ‖v a‖) ^ p :=
    Finset.sum_nonneg fun a _ => Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)) _
  calc (∑ a, (c' a ^ (1 / p - 1 / 2) * ‖u a‖) ^ p) ^ (1 / p)
      ≤ (∑ a, (K * (c a ^ (1 / p - 1 / 2) * ‖v a‖)) ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg
          (mul_nonneg (Real.rpow_nonneg (hc' a).le _) (norm_nonneg _)) _)
          (Finset.sum_le_sum fun a _ => Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg (hc' a).le _) (norm_nonneg _)) (h a) hp.le)
          (by positivity)
    _ = K * (∑ a, (c a ^ (1 / p - 1 / 2) * ‖v a‖) ^ p) ^ (1 / p) := by
        simp_rw [Real.mul_rpow hK (mul_nonneg (Real.rpow_nonneg (hc _).le _) (norm_nonneg _))]
        rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg hK _) hS, ← Real.rpow_mul hK,
          mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Minkowski's inequality for `‖·‖_{p,c}`, `p ≥ 1`. -/
private theorem jr_wNorm_add {p : ℝ} (hp : 1 ≤ p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (u v : Site l → ℂ) : wNorm p c (u + v) ≤ wNorm p c u + wNorm p c v := by
  have hp0 : 0 < p := by linarith
  rw [jr_wNorm_eq_lp hp0 hc, jr_wNorm_eq_lp hp0 hc, jr_wNorm_eq_lp hp0 hc]
  have hk : ∀ a, 0 ≤ c a ^ (1 / p - 1 / 2) := fun a => Real.rpow_nonneg (hc a).le _
  calc (∑ a, (c a ^ (1 / p - 1 / 2) * ‖(u + v) a‖) ^ p) ^ (1 / p)
      ≤ (∑ a, (c a ^ (1 / p - 1 / 2) * ‖u a‖ + c a ^ (1 / p - 1 / 2) * ‖v a‖) ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg
          (mul_nonneg (hk a) (norm_nonneg _)) _) (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        refine Real.rpow_le_rpow (mul_nonneg (hk a) (norm_nonneg _)) ?_ hp0.le
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_add_le (u a) (v a)) (hk a)
    _ ≤ _ := Real.Lp_add_le_of_nonneg Finset.univ hp (fun a _ => mul_nonneg (hk a) (norm_nonneg _))
          (fun a _ => mul_nonneg (hk a) (norm_nonneg _))

/-- `‖u‖_{4,c}⁴ = Σ c_a⁻¹|u_a|⁴`. -/
private theorem jr_wNorm_four_pow {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (u : Site l → ℂ) :
    wNorm 4 c u ^ 4 = ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 := by
  have hS : 0 ≤ ∑ a, c a ^ (1 - (4 : ℝ) / 2) * ‖u a‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  unfold wNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.rpow_neg_one]

/-! ### Mixed norms -/

/-- A mixed-norm bound has a nonnegative constant. -/
private theorem jr_mixLe_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c M t) : 0 ≤ t := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty (Site l))
  have h1 := h (Pi.single a 1)
  have h2 : 0 < wNorm (4 / 3) c (Pi.single a (1 : ℂ)) := by
    unfold wNorm
    refine Real.rpow_pos_of_pos (Finset.sum_pos' (fun b _ => mul_nonneg
      (Real.rpow_nonneg (hc b).le _) (Real.rpow_nonneg (norm_nonneg _) _))
      ⟨a, Finset.mem_univ a, ?_⟩) _
    simp only [Pi.single_eq_same, norm_one, Real.one_rpow, mul_one]
    exact Real.rpow_pos_of_pos (hc a) _
  have h3 := jr_wNorm_nonneg 4 (fun b => (hc b).le) (M *ᵥ Pi.single a (1 : ℂ))
  by_contra ht
  push Not at ht
  nlinarith

/-- Sums of mixed-norm bounds add. -/
private theorem jr_mixLe_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hM : MixLe c M s) (hN : MixLe c N t) :
    MixLe c (M + N) (s + t) := by
  intro x
  rw [Matrix.add_mulVec, add_mul]
  exact (jr_wNorm_add (by norm_num) hc _ _).trans (add_le_add (hM x) (hN x))

/-- A mixed-norm bound is monotone in the constant. -/
private theorem jr_mixLe_mono {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hM : MixLe c M s) (hst : s ≤ t) : MixLe c M t :=
  fun x => (hM x).trans (mul_le_mul_of_nonneg_right hst (jr_wNorm_nonneg _ (fun a => (hc a).le) _))

/-- The zero matrix has every nonnegative mixed-norm bound. -/
private theorem jr_mixLe_zero {c : Site l → ℝ} (hc : ∀ a, 0 < c a) {t : ℝ} (ht : 0 ≤ t) :
    MixLe c (0 : Matrix (Site l) (Site l) ℂ) t := by
  intro x
  rw [Matrix.zero_mulVec]
  have h0 : wNorm 4 c (0 : Site l → ℂ) = 0 := by
    simp [wNorm, Real.zero_rpow]
  rw [h0]
  exact mul_nonneg ht (jr_wNorm_nonneg _ (fun a => (hc a).le) _)

/-- A diagonal factor with entries of modulus at most `k` multiplies a mixed-norm bound by `k`. -/
private theorem jr_mixLe_diag {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {N : Matrix (Site l) (Site l) ℂ} {t k : ℝ} (hk : 0 ≤ k) (Λ : Site l → ℝ)
    (hΛ : ∀ a, |Λ a| ≤ k) (hN : MixLe c N t) :
    MixLe c (diagonal (fun a => ((Λ a : ℝ) : ℂ)) * N) (k * t) := by
  intro x
  rw [← Matrix.mulVec_mulVec]
  calc wNorm 4 c (diagonal (fun a => ((Λ a : ℝ) : ℂ)) *ᵥ (N *ᵥ x))
      ≤ k * wNorm 4 c (N *ᵥ x) := by
        refine jr_wNorm_le (by norm_num) hc hc hk fun a => ?_
        rw [mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := Real.rpow_nonneg (hc a).le (1 / 4 - 1 / 2 : ℝ)
        calc c a ^ (1 / 4 - 1 / 2 : ℝ) * (|Λ a| * ‖(N *ᵥ x) a‖)
            = |Λ a| * (c a ^ (1 / 4 - 1 / 2 : ℝ) * ‖(N *ᵥ x) a‖) := by ring
          _ ≤ k * (c a ^ (1 / 4 - 1 / 2 : ℝ) * ‖(N *ᵥ x) a‖) :=
            mul_le_mul_of_nonneg_right (hΛ a) (mul_nonneg this (norm_nonneg _))
    _ ≤ k * (t * wNorm (4 / 3) c x) := mul_le_mul_of_nonneg_left (hN x) hk
    _ = k * t * wNorm (4 / 3) c x := by ring

/-- Change of measure: if `c' ≥ ρ²c` then a mixed-norm bound `t` for `c` gives `t/ρ` for `c'`. -/
private theorem jr_mixLe_measure {c c' : Site l → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a)
    {ρ : ℝ} (hρ : 0 < ρ) (hcc : ∀ a, ρ ^ 2 * c a ≤ c' a) {M : Matrix (Site l) (Site l) ℂ}
    {t : ℝ} (h : MixLe c M t) : MixLe c' M (t / ρ) := by
  have ht := jr_mixLe_nonneg hc h
  set K : ℝ := ρ ^ (-(1 / 2) : ℝ) with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg hρ.le _
  have hKK : K * K = ρ⁻¹ := by
    rw [hK, ← Real.rpow_add hρ]
    norm_num [Real.rpow_neg_one]
  have h4 : ∀ a, c' a ^ (1 / 4 - 1 / 2 : ℝ) ≤ K * c a ^ (1 / 4 - 1 / 2 : ℝ) := by
    intro a
    have e1 : c' a ^ (1 / 4 - 1 / 2 : ℝ) ≤ (ρ ^ 2 * c a) ^ (1 / 4 - 1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by have := hc a; positivity) (hcc a) (by norm_num)
    rw [Real.mul_rpow (by positivity) (hc a).le, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le] at e1
    have e2 : ρ ^ ((2 : ℕ) * (1 / 4 - 1 / 2 : ℝ)) = K := by
      rw [hK]; norm_num
    rw [e2] at e1
    linarith
  have h43 : ∀ a, c a ^ (1 / (4 / 3) - 1 / 2 : ℝ) ≤ K * c' a ^ (1 / (4 / 3) - 1 / 2 : ℝ) := by
    intro a
    have hle : c a ≤ (ρ ^ 2)⁻¹ * c' a := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      exact hcc a
    have e1 : c a ^ (1 / (4 / 3) - 1 / 2 : ℝ) ≤ ((ρ ^ 2)⁻¹ * c' a) ^ (1 / (4 / 3) - 1 / 2 : ℝ) :=
      Real.rpow_le_rpow (hc a).le hle (by norm_num)
    rw [Real.mul_rpow (by positivity) (hc' a).le, Real.inv_rpow (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hρ.le] at e1
    have e2 : (ρ ^ ((2 : ℕ) * (1 / (4 / 3) - 1 / 2 : ℝ)))⁻¹ = K := by
      rw [hK, ← Real.rpow_neg hρ.le]; norm_num
    rw [e2] at e1
    linarith
  intro x
  have a1 : wNorm 4 c' (M *ᵥ x) ≤ K * wNorm 4 c (M *ᵥ x) :=
    jr_wNorm_le (by norm_num) hc hc' hK0 fun a => by
      calc _ ≤ K * c a ^ (1 / 4 - 1 / 2 : ℝ) * ‖(M *ᵥ x) a‖ :=
            mul_le_mul_of_nonneg_right (h4 a) (norm_nonneg _)
        _ = _ := by ring
  have a2 : wNorm (4 / 3) c x ≤ K * wNorm (4 / 3) c' x :=
    jr_wNorm_le (by norm_num) hc' hc hK0 fun a => by
      calc _ ≤ K * c' a ^ (1 / (4 / 3) - 1 / 2 : ℝ) * ‖x a‖ :=
            mul_le_mul_of_nonneg_right (h43 a) (norm_nonneg _)
        _ = _ := by ring
  calc wNorm 4 c' (M *ᵥ x) ≤ K * wNorm 4 c (M *ᵥ x) := a1
    _ ≤ K * (t * wNorm (4 / 3) c x) := mul_le_mul_of_nonneg_left (h x) hK0
    _ ≤ K * (t * (K * wNorm (4 / 3) c' x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2 ht) hK0
    _ = t / ρ * wNorm (4 / 3) c' x := by
        rw [div_eq_mul_inv t ρ, ← hKK]; ring

/-! ### Operator norms -/

/-- `‖M‖_{2→2} ≤ t` from the norm inequality for `ℓ²`. -/
private theorem jr_opNormLe_of_wNorm {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : ∀ x, wNorm 2 (fun _ : Site l => (1 : ℝ)) (M *ᵥ x) ≤
      t * wNorm 2 (fun _ : Site l => (1 : ℝ)) x) : OpNormLe M t := by
  intro x
  have h1 := h x
  rw [jr_wNorm_two, jr_wNorm_two] at h1
  have hA : 0 ≤ ∑ a, ‖(M *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hB : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  calc ∑ a, ‖(M *ᵥ x) a‖ ^ 2 = (Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2)) ^ 2 := (Real.sq_sqrt hA).symm
    _ ≤ (t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    _ = t ^ 2 * ∑ a, ‖x a‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB]

/-- `‖Mx‖₂ ≤ t‖x‖₂` from `‖M‖_{2→2} ≤ t`. -/
private theorem jr_wNorm_of_opNormLe {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c (M *ᵥ x) ≤ t * wNorm 2 c x := by
  rw [jr_wNorm_two, jr_wNorm_two, ← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h x)

/-- Operator bounds add. -/
private theorem jr_opNormLe_add {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : OpNormLe A a) (hB : OpNormLe B b) : OpNormLe (A + B) (a + b) := by
  refine jr_opNormLe_of_wNorm fun x => ?_
  rw [Matrix.add_mulVec]
  calc _ ≤ _ := jr_wNorm_add (by norm_num) (fun _ => one_pos) _ _
    _ ≤ a * wNorm 2 _ x + b * wNorm 2 _ x :=
        add_le_add (jr_wNorm_of_opNormLe ha hA _ x) (jr_wNorm_of_opNormLe hb hB _ x)
    _ = _ := by ring

/-- `v*v = ‖v‖₂²`. -/
private theorem jr_star_dot (v : Site l → ℂ) : star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

/-- For a Hermitian `H` and real `w`: `‖(H − iw)x‖² = ‖Hx‖² + w²‖x‖²`. -/
private theorem jr_shift_sq {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) (w : ℝ)
    (x : Site l → ℂ) :
    ∑ a, ‖((H - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ x) a‖ ^ 2 =
      (∑ a, ‖(H *ᵥ x) a‖ ^ 2) + w ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
  set u : Site l → ℂ := H *ᵥ x with hu
  set c : ℂ := Complex.I * (w : ℂ) with hc
  have hMx : (H - c • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ x = u - c • x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcomm : star u ⬝ᵥ x = star x ⬝ᵥ u := by
    rw [hu, star_mulVec, ← Matrix.dotProduct_mulVec, hH.eq]
  have hstar : star c = -c := by
    rw [hc, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have key : star (u - c • x) ⬝ᵥ (u - c • x) =
      star u ⬝ᵥ u + (w : ℂ) ^ 2 * (star x ⬝ᵥ x) := by
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [hcomm, hstar]
    have hc2 : c * c = -(w : ℂ) ^ 2 := by
      rw [hc]
      linear_combination ((w : ℂ) ^ 2) * Complex.I_sq
    linear_combination (-(star x ⬝ᵥ x)) * hc2
  rw [hMx]
  rw [jr_star_dot, jr_star_dot, jr_star_dot] at key
  exact_mod_cast key

/-- `C_ω = (L − iω)⁻¹` under `C⁻¹ = L − i`. -/
private theorem jr_passiveC {d : RespData l}
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (w : ℝ) : passiveC d.C w = ((realL d).map Complex.ofReal -
      (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
  rw [passiveC, hroot, sub_sub, ← add_smul]
  congr 3
  push_cast
  ring

/-- `‖ωC_ω‖ ≤ 1` for `C⁻¹ = L − i` with `L` real symmetric, `ω > 0`. -/
private theorem jr_passive_op {d : RespData l}
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {w : ℝ} (hw : 0 < w) : OpNormLe ((w : ℂ) • passiveC d.C w) 1 := by
  set H : Matrix (Site l) (Site l) ℂ := (realL d).map Complex.ofReal with hH
  set M : Matrix (Site l) (Site l) ℂ := H - (Complex.I * (w : ℂ)) • 1 with hM
  have hHerm : H.IsHermitian := by
    ext i j
    simp only [hH, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal, hL.apply i j]
  have hbound : ∀ x, w ^ 2 * ∑ a, ‖x a‖ ^ 2 ≤ ∑ a, ‖(M *ᵥ x) a‖ ^ 2 := by
    intro x
    rw [hM, jr_shift_sq hHerm w x]
    have : 0 ≤ ∑ a, ‖(H *ᵥ x) a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    linarith
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [injective_iff_map_eq_zero (Matrix.mulVecLin M)]
    intro x hx
    have h0 : M *ᵥ x = 0 := hx
    have := hbound x
    rw [h0] at this
    simp only [Pi.zero_apply, norm_zero] at this
    have hs : ∑ a, ‖x a‖ ^ 2 = 0 := by
      have h1 : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
      have h2 : w ^ 2 * ∑ a, ‖x a‖ ^ 2 ≤ 0 := by simpa using this
      nlinarith [pow_pos hw 2]
    funext a
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖x a‖)).1 hs a
      (Finset.mem_univ a)
    simpa using this
  have hU : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  rw [jr_passiveC hroot w]
  intro y
  set x : Site l → ℂ := M⁻¹ *ᵥ y with hx
  have hMx : M *ᵥ x = y := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have h1 := hbound x
  rw [hMx] at h1
  have e : ∑ a, ‖(((w : ℂ) • M⁻¹) *ᵥ y) a‖ ^ 2 = w ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
    rw [Matrix.smul_mulVec, ← hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [e]
  linarith

/-- The counting-vector norm of `Stage.Interp` is `wNorm`. -/
private theorem jr_pcNorm_eq (p : ℝ) (c : Site l → ℝ) (x : Site l → ℂ) :
    pcNorm p c x = wNorm p c x := rfl

/-- Interpolation of the conjugation weights: from `‖ωC_ω‖ ≤ 1` and the bound `C` at the rate
`a_*` to `C^{q/a_*}` at the rate `q ≤ a_*`. -/
private theorem jr_conj_interp {d : RespData l} {aS bS R σ C q : ℝ} {F : Site l → ℝ}
    {T : Matrix (Site l) (Site l) ℂ} (haS : 0 < aS) (hq : 0 ≤ q) (hqa : q ≤ aS) (hC : 0 ≤ C)
    (hT0 : OpNormLe T 1)
    (hT1 : OpNormLe (expWeight d aS bS R σ F * T * expWeight d aS bS R (-σ) F) C) :
    OpNormLe (expWeight d q bS R σ F * T * expWeight d q bS R (-σ) F) (C ^ (q / aS)) := by
  set θ : ℝ := q / aS with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hq haS.le
  have hθ1 : θ ≤ 1 := (div_le_one haS).2 hqa
  have haθ : aS * θ = q := by rw [hθ]; field_simp
  set w' : Site l → ℝ := fun a => Real.exp (σ * aS * (F a * Real.sqrt d.h / R) ^ bS) with hw'
  have hw'pos : ∀ a, 0 < w' a := fun a => Real.exp_pos _
  have hE1 : wPow w' 1 = expWeight d aS bS R σ F := by
    simp [wPow, expWeight, hw', Real.rpow_one]
  have hE2 : wPow w' (-1) = expWeight d aS bS R (-σ) F := by
    simp only [wPow, expWeight, hw', Real.rpow_neg_one, ← Real.exp_neg, neg_mul]
  have hE3 : wPow w' θ = expWeight d q bS R σ F := by
    simp only [wPow, expWeight, hw', ← Real.exp_mul]
    congr 2
    funext a
    congr 2
    rw [← haθ]
    ring
  have hE4 : wPow w' (-θ) = expWeight d q bS R (-σ) F := by
    simp only [wPow, expWeight, hw', ← Real.exp_mul]
    congr 2
    funext a
    congr 2
    rw [← haθ]
    ring
  refine jr_opNormLe_of_wNorm fun x => ?_
  have h := pcOp_conj (fun _ : Site l => (1 : ℝ)) w' (fun _ => one_pos) hw'pos T 2 2 θ 1 C
    (by norm_num) (by norm_num) ⟨hθ0, hθ1⟩ zero_le_one hC
    (fun x => by
      rw [jr_pcNorm_eq, jr_pcNorm_eq]
      exact jr_wNorm_of_opNormLe zero_le_one hT0 (fun _ => (1 : ℝ)) x)
    (fun x => by
      rw [hE1, hE2, jr_pcNorm_eq, jr_pcNorm_eq]
      exact jr_wNorm_of_opNormLe hC hT1 (fun _ => (1 : ℝ)) x) x
  rw [hE3, hE4, Real.one_rpow, one_mul, jr_pcNorm_eq, jr_pcNorm_eq] at h
  exact h

/-! ### Distance functions -/

/-- The cyclic distance is the absolute value of the least-absolute-value representative. -/
private theorem jr_cyclicDist_eq (x y : ZMod l) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- Adding an integer `k` moves the least-absolute-value representative by at most `|k|`. -/
private theorem jr_valMinAbs_add_le (a : ZMod l) (k : ℤ) :
    (a + k).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + k.natAbs := by
  have h := ZMod.natAbs_min_of_le_div_two l (a + k).valMinAbs (a.valMinAbs + k)
    (by push_cast [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  omega

/-- The triangle inequality for the cyclic distance. -/
private theorem jr_cyclicDist_triangle (a b c : ZMod l) :
    cyclicDist a c ≤ cyclicDist a b + cyclicDist b c := by
  rw [jr_cyclicDist_eq, jr_cyclicDist_eq, jr_cyclicDist_eq]
  have h := jr_valMinAbs_add_le (a - b) (b - c).valMinAbs
  rw [ZMod.coe_valMinAbs, sub_add_sub_cancel] at h
  omega

/-- The triangle inequality for the torus distance. -/
private theorem jr_torusDist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h1 := jr_cyclicDist_triangle x.1 y.1 z.1
  have h2 := jr_cyclicDist_triangle x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- The distance to a point is a nonnegative `1`-Lipschitz function. -/
private theorem jr_lipOne_dist (x : Site l) : LipOne (fun z => (torusDist x z : ℝ)) := by
  refine ⟨fun _ => by positivity, fun z z' => ?_⟩
  have h1 : (torusDist x z : ℝ) ≤ torusDist x z' + torusDist z' z := by
    exact_mod_cast jr_torusDist_triangle x z' z
  have h2 : (torusDist x z' : ℝ) ≤ torusDist x z + torusDist z z' := by
    exact_mod_cast jr_torusDist_triangle x z z'
  have h3 : (torusDist z' z : ℝ) = torusDist z z' := by rw [jr_torusDist_comm z' z]
  rw [abs_le]
  constructor <;> linarith

/-- Operator bounds are monotone in the constant. -/
private theorem jr_opNormLe_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (h : OpNormLe M s) (hst : s ≤ t) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-! ### Weighted polynomial bound of (14.4) -/

/-- `(1 + u)^{v'} ≤ K e^{q u^b}` for `u ≥ 0` with a constant `K` depending on `q, b, v'`. -/
private theorem jr_poly_exp (q bS : ℝ) (v' : ℕ) (hq : 0 < q) (hb : 0 < bS) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ v' ≤ K * Real.exp (q * u ^ bS) := by
  set n : ℕ := ⌈(v' : ℝ) / bS⌉₊ with hn
  have hvn : (v' : ℝ) ≤ bS * n := by
    have := Nat.le_ceil ((v' : ℝ) / bS)
    rw [div_le_iff₀ hb] at this
    linarith
  set B : ℝ := (n.factorial : ℝ) / q ^ n with hB
  have hB0 : 0 ≤ B := by positivity
  have h2v : (1 : ℝ) ≤ 2 ^ v' := one_le_pow₀ (by norm_num)
  refine ⟨2 ^ v' * (1 + B), by nlinarith, fun u hu => ?_⟩
  have hK : 2 ^ v' ≤ 2 ^ v' * (1 + B) := by nlinarith
  have he : 1 ≤ Real.exp (q * u ^ bS) := Real.one_le_exp (by positivity)
  rcases le_total u 1 with hu1 | hu1
  · calc (1 + u) ^ v' ≤ 2 ^ v' := pow_le_pow_left₀ (by linarith) (by linarith) v'
      _ ≤ 2 ^ v' * (1 + B) := hK
      _ ≤ 2 ^ v' * (1 + B) * Real.exp (q * u ^ bS) := le_mul_of_one_le_right (by positivity) he
  · have h1 : (1 + u) ^ v' ≤ 2 ^ v' * u ^ v' := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) v'
    have h2 : u ^ v' ≤ (u ^ bS) ^ n := by
      rw [← Real.rpow_natCast u v', ← Real.rpow_natCast (u ^ bS) n,
        ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hu1 hvn
    have h3 : (u ^ bS) ^ n ≤ B * Real.exp (q * u ^ bS) := by
      have := Real.pow_div_factorial_le_exp (q * u ^ bS) (by positivity) n
      rw [div_le_iff₀ (by positivity), mul_pow] at this
      rw [hB, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc (1 + u) ^ v' ≤ 2 ^ v' * u ^ v' := h1
      _ ≤ 2 ^ v' * (B * Real.exp (q * u ^ bS)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ ≤ 2 ^ v' * (1 + B) * Real.exp (q * u ^ bS) := by
          have := Real.exp_pos (q * u ^ bS)
          nlinarith [mul_pos (pow_pos two_pos v') this]

/-! ### The columns `Y_x` with their weights -/

/-- The entries of `w_x Y_x` have norm `exp(q r_xz^b)|Y_x(z)|`. -/
private theorem jr_wcol_norm (e : RespData l) (q bS R : ℝ) (x z : Site l) :
    ‖(setWeight e q bS R {x} *ᵥ colY e x) z‖ =
      Real.exp (q * rDist e R x z ^ bS) * ‖colY e x z‖ := by
  rw [jr_setWeight_norm, jr_rhoSet_single, jr_rho_comm]
  rfl

/-- The late sum of (14.3) at rate `4q` is the fourth power of the weighted column norm. -/
private theorem jr_late_eq {e : RespData l} {q bS R : ℝ} (hm : 0 < e.m) (hs : e.Cᵀ = e.C)
    (hc : ∀ x, 0 < e.mass x) (x : Site l) :
    ∑ z, e.mass z * Real.exp (4 * q * rDist e R x z ^ bS) * e.D x z ^ 2 =
      wNorm 4 e.mass (setWeight e q bS R {x} *ᵥ colY e x) ^ 4 := by
  rw [jr_wNorm_four_pow hc]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 := jr_late_term hm hs (hc x) (hc z)
  rw [jr_wcol_norm, mul_pow]
  have h4 : Real.exp (q * rDist e R x z ^ bS) ^ 4 = Real.exp (4 * q * rDist e R x z ^ bS) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [h4]
  calc e.mass z * Real.exp (4 * q * rDist e R x z ^ bS) * e.D x z ^ 2
      = Real.exp (4 * q * rDist e R x z ^ bS) * (e.mass z * e.D x z ^ 2) := by ring
    _ = _ := by rw [h1]; ring

/-- The first line of (14.3) at rate `q` is at most the squared `ℓ²` norm of `w_x Y_x`. -/
private theorem jr_first_le {e : RespData l} {q bS R : ℝ} (hm : 0 < e.m) (hs : e.Cᵀ = e.C)
    (hc : ∀ x, 0 < e.mass x) (hq : 0 ≤ q) (hR : 0 < R) (x : Site l) :
    ∑ z, Real.exp (q * rDist e R x z ^ bS) * e.P x z ≤
      ∑ z, ‖(setWeight e q bS R {x} *ᵥ colY e x) z‖ ^ 2 := by
  refine Finset.sum_le_sum fun z _ => ?_
  rw [jr_wcol_norm, mul_pow, jr_P_eq hm hs (hc x) (hc z)]
  have h1 : 1 ≤ Real.exp (q * rDist e R x z ^ bS) := by
    have := jr_wt_ge_one (bS := bS) e hq hR z {x}
    rwa [jr_rhoSet_single, jr_rho_comm] at this
  have h2 : 0 ≤ ‖colY e x z‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp
    (q * rDist e R x z ^ bS)) h2)]

/-- The squared `ℓ²` norm of `w_x Y_x` is at most the first line of (14.3) at rate `a_* ≥ 2q`. -/
private theorem jr_first_old {e : RespData l} {q aS bS R C : ℝ} (hm : 0 < e.m)
    (hs : e.Cᵀ = e.C) (hc : ∀ x, 0 < e.mass x) (hqa : 2 * q ≤ aS)
    (hR : 0 < R) (hSF : ∀ x, ∑ z, Real.exp (aS * rDist e R x z ^ bS) * e.P x z ≤ C) (x : Site l) :
    ∑ z, ‖(setWeight e q bS R {x} *ᵥ colY e x) z‖ ^ 2 ≤ C := by
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) (hSF x)
  rw [jr_wcol_norm, mul_pow, jr_P_eq hm hs (hc x) (hc z), ← Real.exp_natCast_mul]
  have hr : 0 ≤ rDist e R x z ^ bS := by
    have : 0 ≤ rDist e R x z := by
      simp only [rDist, RespData.rho]
      positivity
    exact Real.rpow_nonneg this _
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  push_cast
  nlinarith

/-- The bound of the late sum from the fourth-power estimate. -/
private theorem jr_late_arith {C A ξ a₀ : ℝ} (hC : 0 < C) (hA : 0 < A) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1 / 2) (ha₀ : 0 ≤ a₀) (h4 : a₀ ^ 4 * (1 - ξ) ^ 2 ≤ C) :
    (a₀ + ξ * A) ^ 4 ≤ C + 12 * ξ * (1 + C + A) ^ 4 := by
  have h1 : a₀ ^ 4 ≤ C * (1 + 6 * ξ) := by
    have e : 1 ≤ (1 + 6 * ξ) * (1 - ξ) ^ 2 := by
      have h5 : 0 ≤ ξ * (1 - 2 * ξ) := mul_nonneg hξ0 (by linarith)
      nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ 4 - 3 * ξ)]
    have h0 : 0 ≤ a₀ ^ 4 := by positivity
    calc a₀ ^ 4 = a₀ ^ 4 * 1 := (mul_one _).symm
      _ ≤ a₀ ^ 4 * ((1 + 6 * ξ) * (1 - ξ) ^ 2) := mul_le_mul_of_nonneg_left e h0
      _ = (a₀ ^ 4 * (1 - ξ) ^ 2) * (1 + 6 * ξ) := by ring
      _ ≤ C * (1 + 6 * ξ) := mul_le_mul_of_nonneg_right h4 (by linarith)
  have h2 : a₀ ≤ 1 + C := by
    have : a₀ ^ 4 ≤ (1 + C) ^ 4 := by
      calc a₀ ^ 4 ≤ C * (1 + 6 * ξ) := h1
        _ ≤ 4 * C := by nlinarith
        _ ≤ (1 + C) ^ 4 := by nlinarith [pow_pos hC 2, pow_pos hC 3, pow_pos hC 4]
    exact (pow_le_pow_iff_left₀ ha₀ (by linarith) (by norm_num)).1 this
  set S : ℝ := (1 + C + A) ^ 4 with hS
  have hb : 0 ≤ ξ * A := mul_nonneg hξ0 hA.le
  have hs1 : a₀ + ξ * A ≤ 1 + C + A := by nlinarith
  have hS1 : 1 ≤ 1 + C + A := by linarith
  have hCS : C ≤ S := by
    calc C ≤ 1 + C + A := by linarith
      _ = (1 + C + A) ^ 1 := (pow_one _).symm
      _ ≤ S := pow_le_pow_right₀ hS1 (by norm_num)
  have hAS : A ≤ 1 + C + A := by linarith
  have h5 : (a₀ + ξ * A) ^ 4 - a₀ ^ 4 ≤ 4 * (ξ * A) * (a₀ + ξ * A) ^ 3 := by
    set s := a₀ + ξ * A with hs
    have hxs : a₀ ≤ s := by linarith
    have e : s ^ 4 - a₀ ^ 4 = (s - a₀) * (s ^ 3 + s ^ 2 * a₀ + s * a₀ ^ 2 + a₀ ^ 3) := by ring
    have e2 : s - a₀ = ξ * A := by rw [hs]; ring
    rw [e, e2]
    have hle : s ^ 3 + s ^ 2 * a₀ + s * a₀ ^ 2 + a₀ ^ 3 ≤ 4 * s ^ 3 := by
      have := pow_le_pow_left₀ ha₀ hxs 2
      have := pow_le_pow_left₀ ha₀ hxs 3
      nlinarith [mul_nonneg ha₀ (sq_nonneg s), mul_le_mul_of_nonneg_left hxs (sq_nonneg s),
      mul_le_mul_of_nonneg_left hxs (sq_nonneg a₀), mul_nonneg (sq_nonneg s) ha₀]
    calc ξ * A * (s ^ 3 + s ^ 2 * a₀ + s * a₀ ^ 2 + a₀ ^ 3) ≤ ξ * A * (4 * s ^ 3) :=
          mul_le_mul_of_nonneg_left hle hb
      _ = 4 * (ξ * A) * s ^ 3 := by ring
  have h6 : 4 * (ξ * A) * (a₀ + ξ * A) ^ 3 ≤ 4 * ξ * S := by
    have : (a₀ + ξ * A) ^ 3 ≤ (1 + C + A) ^ 3 := pow_le_pow_left₀ (by positivity) hs1 3
    calc 4 * (ξ * A) * (a₀ + ξ * A) ^ 3 ≤ 4 * (ξ * A) * (1 + C + A) ^ 3 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 4 * (ξ * (1 + C + A)) * (1 + C + A) ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = 4 * ξ * S := by rw [hS]; ring
  nlinarith

/-- `C^θ ≤ C + 1` for `C > 0` and `θ ∈ [0, 1]`. -/
private theorem jr_rpow_le {C θ : ℝ} (hC : 0 < C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    C ^ θ ≤ C + 1 := by
  rcases le_total 1 C with h | h
  · calc C ^ θ ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hθ1
      _ = C := Real.rpow_one C
      _ ≤ C + 1 := by linarith
  · linarith [Real.rpow_le_one hC.le h hθ0]

/-- The ratio of the weight `(1 + ρ)^{v'}` to `exp(q (ρ/R)^b)` is at most `K R^{v'}`. -/
private theorem jr_poly_ratio {q bS R K : ℝ} {v' : ℕ} (hR : 1 ≤ R)
    (hK : ∀ u : ℝ, 0 ≤ u → (1 + u) ^ v' ≤ K * Real.exp (q * u ^ bS)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (1 + ρ) ^ v' / Real.exp (q * (ρ / R) ^ bS) ≤ K * R ^ v' := by
  have hR0 : 0 < R := by linarith
  have h1 : (1 + ρ) ^ v' ≤ R ^ v' * (1 + ρ / R) ^ v' := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ v'
    have : R * (1 + ρ / R) = R + ρ := by field_simp
    linarith
  have h2 := hK (ρ / R) (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  calc (1 + ρ) ^ v' ≤ R ^ v' * (1 + ρ / R) ^ v' := h1
    _ ≤ R ^ v' * (K * Real.exp (q * (ρ / R) ^ bS)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K * R ^ v' * Real.exp (q * (ρ / R) ^ bS) := by ring

/-- The margins of §15.3 [co:reset] for two positive solutions with the same `𝔪, β`: from
(15.3)–(15.5) at `ξ ≤ 1/2` and coefficient `q ≤ a_*/2`, with `|y⁺/y − 1| ≤ ξ`, the new measure is
within `1 + C_mξ`; the first line of (14.3) passes to the new state at rate `q`; the second line of
(14.3) at rate `4q` and the terminal bounds (14.4) of order `v'` pass with additive changes; and,
with `𝔟^{−b_j}A⁴ ≤ B` and `ξ ≤ 𝔟^{−b_j}`, a fourth column change is at most
`𝔟^{−3b_j/4}B^{1/4}`. -/
theorem jump_margins (C aS bS q : ℝ) (v' : ℕ) (hC : 0 < C) (haS : 0 < aS) (hbS : 0 < bS)
    (hb1 : bS < 1) (hq : 0 < q) (hqa : q ≤ aS / 2) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (𝔟 ξ A B R C' : ℝ),
      0 < 𝔟 → 0 ≤ ξ → ξ ≤ 1 / 2 → 0 < A → 1 ≤ R →
      d'.m = d.m → d'.β = d.β → 0 < d.β → 0 < d.m → (∀ x, C⁻¹ ≤ d.y x ∧ d.y x ≤ C) →
      d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
      (realL d).IsSymm →
      d'.C⁻¹ = (realL d').map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) →
      (realL d').IsSymm →
      (∀ x, |d'.y x / d.y x - 1| ≤ ξ) →
      JumpActive' d d' ξ → JumpPassive d d' ξ A →
      JumpWeighted' d.mass d d' ξ A q bS R → JumpWeighted' d'.mass d d' ξ A q bS R →
      SpatialFirst d distFam aS bS R C →
      (∀ x, |d'.mass x / d.mass x - 1| ≤ Cm * ξ) ∧
      SpatialFirst d' distFam q bS R (Cm * (C + 1)) ∧
      (SpatialLate d (4 * q) bS R C →
        SpatialLate d' (4 * q) bS R (C + Cm * ξ * (1 + C + A) ^ 4)) ∧
      (TerminalEnd d v' C' →
        TerminalEnd d' v' (C' * (1 + Cm * ξ) + Cm * ξ * R ^ v' * A ^ 2)) ∧
      (𝔟 ^ (-bjExp) * A ^ 4 ≤ B → ξ ≤ 𝔟 ^ (-bjExp) →
        ∀ x, wNorm 4 d'.mass (colY d' x - colY d x) ≤
          𝔟 ^ (-(3 * bjExp / 4)) * B ^ (1 / 4 : ℝ)) := by
  obtain ⟨K, hK1, hK⟩ := jr_poly_exp q bS v' hq hbS
  refine ⟨max 12 K, lt_max_of_lt_left (by norm_num), ?_⟩
  intro l _ d d' 𝔟 ξ A B R C' h𝔟 hξ0 hξ1 hA hR hm hβ hβpos hmpos hy hroot hL hroot' hL' hr hAct
    hPas hW1 hW2 hSF
  set Cm : ℝ := max 12 K with hCm
  have hCm12 : 12 ≤ Cm := le_max_left _ _
  have hCmK : K ≤ Cm := le_max_right _ _
  have hR0 : 0 < R := by linarith
  have hh : 0 < d.h := div_pos hβpos hmpos
  have hh' : d'.h = d.h := jr_h_eq hm hβ
  have hm' : 0 < d'.m := by rw [hm]; exact hmpos
  have hyd : ∀ x, 0 < d.y x := fun x => lt_of_lt_of_le (inv_pos.2 hC) (hy x).1
  have hcd : ∀ x, 0 < d.mass x := fun x => jr_mass_pos hh (hyd x)
  have hrr : ∀ x, 1 - ξ ≤ d'.y x / d.y x ∧ d'.y x / d.y x ≤ 1 + ξ := fun x => by
    have := abs_le.1 (hr x)
    constructor <;> linarith [this.1, this.2]
  have hyd' : ∀ x, 0 < d'.y x := fun x => by
    have h1 : 0 < d'.y x / d.y x := by linarith [(hrr x).1]
    exact (div_pos_iff_of_pos_right (hyd x)).1 h1
  have hh'pos : 0 < d'.h := by rw [hh']; exact hh
  have hcd' : ∀ x, 0 < d'.mass x := fun x => jr_mass_pos hh'pos (hyd' x)
  have hmass : ∀ x, d'.mass x = (d'.y x / d.y x) ^ 2 * d.mass x := fun x =>
    jr_mass_eq hh' (hyd x)
  have hρ0 : 0 < 1 - ξ := by linarith
  have hρ : ∀ x, (1 - ξ) ^ 2 * d.mass x ≤ d'.mass x := fun x => by
    rw [hmass x]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ0.le (hrr x).1 2) (hcd x).le
  have hsym : d.Cᵀ = d.C := (jr_C_symm hroot hL).2
  have hsym' : d'.Cᵀ = d'.C := (jr_C_symm hroot' hL').2
  have hset : ∀ I : Finset (Site l), setWeight d' q bS R I = setWeight d q bS R I :=
    fun I => jr_setWeight_congr hh' q bS R I
  have hrD : ∀ x z, rDist d' R x z = rDist d R x z := fun x z => by
    simp [rDist, RespData.rho, hh']
  obtain ⟨-, hW24, u₁, u₂, hu12, hM1, hM2⟩ := hW2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the measure ratio
    intro x
    have e : d'.mass x / d.mass x = (d'.y x / d.y x) ^ 2 := by
      rw [hmass x]
      field_simp [(hcd x).ne']
    rw [e]
    obtain ⟨h1, h2⟩ := hrr x
    set r := d'.y x / d.y x with hrdef
    have hξ2 : ξ * ξ ≤ ξ * (1 / 2) := mul_le_mul_of_nonneg_left hξ1 hξ0
    have : |r ^ 2 - 1| ≤ 5 / 2 * ξ := by
      rw [abs_le]
      constructor <;> nlinarith
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) hξ0)
  · -- the first line of (14.3) at the rate `q`
    obtain ⟨s₁, s₂, hs12, hs1, hop, hY⟩ := hW1.1
    have hs2 : 0 ≤ s₂ := by
      obtain ⟨a⟩ := (inferInstance : Nonempty (Site l))
      have := hY a
      rw [jr_wNorm_two] at this
      exact le_trans (Real.sqrt_nonneg _) this
    have hs2' : s₂ ≤ 1 / 2 := by linarith
    refine And.intro (fun x => ?_) (fun w hw F hF σ hσ => ?_)
    · have e1 := jr_first_le (e := d') (q := q) (bS := bS) (R := R) hm' hsym' hcd' hq.le hR0 x
      rw [hset] at e1
      have e2 := jr_first_old (e := d) (q := q) (aS := aS) (bS := bS) (R := R) (C := C) hmpos
        hsym hcd (by linarith) hR0 hSF.1 x
      have e3 : ∑ z, ‖(setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) z‖ ^ 2 ≤ s₂ ^ 2 := by
        have := hY x
        rw [jr_wNorm_two] at this
        have hnn : 0 ≤ ∑ z, ‖(setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) z‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc _ = (Real.sqrt (∑ z, ‖(setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) z‖ ^ 2))
              ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ s₂ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
      have e4 : ∑ z, ‖(setWeight d q bS R {x} *ᵥ colY d' x) z‖ ^ 2 ≤
          2 * (∑ z, ‖(setWeight d q bS R {x} *ᵥ colY d x) z‖ ^ 2) +
            2 * ∑ z, ‖(setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) z‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        have h : (setWeight d q bS R {x} *ᵥ colY d' x) z =
            (setWeight d q bS R {x} *ᵥ colY d x) z +
              (setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) z := by
          rw [Matrix.mulVec_sub]
          simp
        rw [h]
        have := norm_add_le ((setWeight d q bS R {x} *ᵥ colY d x) z)
          ((setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) z)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        nlinarith [h2, norm_nonneg ((setWeight d q bS R {x} *ᵥ colY d x) z),
          norm_nonneg ((setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) z),
          sq_nonneg (‖(setWeight d q bS R {x} *ᵥ colY d x) z‖ -
            ‖(setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) z‖)]
      calc _ ≤ _ := e1
        _ ≤ 2 * C + 2 * s₂ ^ 2 := by linarith
        _ ≤ Cm * (C + 1) := by nlinarith
    · simp only [jr_expWeight_congr hh']
      obtain ⟨x₀, rfl⟩ := hF
      have hF' : LipOne (fun z => (torusDist x₀ z : ℝ)) := jr_lipOne_dist x₀
      have hw0 : 0 < w := by linarith
      have h1 := hop w hw _ hF' σ hσ
      have h2 := jr_conj_interp (d := d) (aS := aS) (bS := bS) (R := R) (σ := σ) (C := C) (q := q)
        (F := fun z => (torusDist x₀ z : ℝ)) (T := (w : ℂ) • passiveC d.C w) haS hq.le
        (by linarith) hC.le (jr_passive_op hroot hL hw0) (hSF.2 w hw _ ⟨x₀, rfl⟩ σ hσ)
      have h3 := jr_opNormLe_add hs1 (Real.rpow_nonneg hC.le _) h1 h2
      have hsplit : expWeight d q bS R σ (fun z => (torusDist x₀ z : ℝ)) *
            ((w : ℂ) • passiveC d'.C w) *
            expWeight d q bS R (-σ) (fun z => (torusDist x₀ z : ℝ)) =
          expWeight d q bS R σ (fun z => (torusDist x₀ z : ℝ)) *
            ((w : ℂ) • (passiveC d'.C w - passiveC d.C w)) *
            expWeight d q bS R (-σ) (fun z => (torusDist x₀ z : ℝ)) +
          expWeight d q bS R σ (fun z => (torusDist x₀ z : ℝ)) *
            ((w : ℂ) • passiveC d.C w) *
            expWeight d q bS R (-σ) (fun z => (torusDist x₀ z : ℝ)) := by
        rw [smul_sub, Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel]
      rw [hsplit]
      have hθ : C ^ (q / aS) ≤ C + 1 :=
        jr_rpow_le hC (div_nonneg hq.le haS.le) ((div_le_one haS).2 (by linarith))
      exact jr_opNormLe_mono (add_nonneg hs1 (Real.rpow_nonneg hC.le _)) h3
        (by nlinarith)
  · -- the second line of (14.3) at the rate `4q`
    intro hlate x
    have eq' := jr_late_eq (e := d') (q := q) (bS := bS) (R := R) hm' hsym' hcd' x
    unfold SpatialLate at hlate
    rw [eq', hset]
    have hold := hlate x
    rw [jr_late_eq (e := d) hmpos hsym hcd x] at hold
    set a₀ := wNorm 4 d'.mass (setWeight d q bS R {x} *ᵥ colY d x) with ha₀def
    have ha₀ : 0 ≤ a₀ := jr_wNorm_nonneg _ (fun a => (hcd' a).le) _
    have ha₀4 : a₀ ^ 4 * (1 - ξ) ^ 2 ≤ C := by
      rw [ha₀def, jr_wNorm_four_pow hcd', Finset.sum_mul]
      rw [jr_wNorm_four_pow hcd] at hold
      refine le_trans (Finset.sum_le_sum fun z _ => ?_) hold
      have key : (1 - ξ) ^ 2 ≤ d'.mass z / d.mass z := (le_div_iff₀ (hcd z)).2 (by linarith [hρ z])
      have hp : 0 ≤ ‖(setWeight d q bS R {x} *ᵥ colY d x) z‖ ^ 4 := by positivity
      calc (d'.mass z)⁻¹ * ‖(setWeight d q bS R {x} *ᵥ colY d x) z‖ ^ 4 * (1 - ξ) ^ 2
          = ((d'.mass z)⁻¹ * (1 - ξ) ^ 2) * ‖(setWeight d q bS R {x} *ᵥ colY d x) z‖ ^ 4 := by
            ring
        _ ≤ (d.mass z)⁻¹ * ‖(setWeight d q bS R {x} *ᵥ colY d x) z‖ ^ 4 := by
            refine mul_le_mul_of_nonneg_right ?_ hp
            calc (d'.mass z)⁻¹ * (1 - ξ) ^ 2 ≤ (d'.mass z)⁻¹ * (d'.mass z / d.mass z) :=
                  mul_le_mul_of_nonneg_left key (inv_nonneg.2 (hcd' z).le)
              _ = (d.mass z)⁻¹ := by field_simp [(hcd' z).ne', (hcd z).ne']
    have ha' : wNorm 4 d'.mass (setWeight d q bS R {x} *ᵥ colY d' x) ≤ a₀ + ξ * A := by
      have hsplit : setWeight d q bS R {x} *ᵥ colY d' x =
          setWeight d q bS R {x} *ᵥ colY d x +
            setWeight d q bS R {x} *ᵥ (colY d' x - colY d x) := by
        rw [← Matrix.mulVec_add, add_sub_cancel]
      rw [hsplit]
      exact (jr_wNorm_add (by norm_num) hcd' _ _).trans (add_le_add_right (hW24 x) _)
    calc wNorm 4 d'.mass (setWeight d q bS R {x} *ᵥ colY d' x) ^ 4 ≤ (a₀ + ξ * A) ^ 4 :=
          pow_le_pow_left₀ (jr_wNorm_nonneg _ (fun a => (hcd' a).le) _) ha' 4
      _ ≤ C + 12 * ξ * (1 + C + A) ^ 4 := jr_late_arith hC hA hξ0 hξ1 ha₀ ha₀4
      _ ≤ C + Cm * ξ * (1 + C + A) ^ 4 := by
          have : 0 ≤ ξ * (1 + C + A) ^ 4 := by positivity
          nlinarith
  · -- the terminal bounds (14.4)
    intro hTE
    obtain ⟨hTE1, hTE2⟩ := hTE
    have hC'0 : 0 ≤ C' := jr_mixLe_nonneg hcd hTE1
    have hu1 : 0 ≤ u₁ := jr_mixLe_nonneg hcd' hM1
    have hu2 : 0 ≤ u₂ := jr_mixLe_nonneg hcd' (hM2 Finset.univ Finset.univ_nonempty)
    have hu1' : u₁ ≤ ξ * A ^ 2 := by linarith
    have hu2' : u₂ ≤ ξ * A ^ 2 := by linarith
    have hinv : C' / (1 - ξ) ≤ C' * (1 + 2 * ξ) := by
      rw [div_le_iff₀ hρ0]
      nlinarith [mul_nonneg hC'0 (mul_nonneg hξ0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ξ))]
    have hRv : 1 ≤ R ^ v' := one_le_pow₀ hR
    have hAA : 0 ≤ ξ * A ^ 2 := by positivity
    have hCC1 : C' / (1 - ξ) + u₁ ≤
        C' * (1 + Cm * ξ) + Cm * ξ * R ^ v' * A ^ 2 := by
      have h1 : C' * (1 + 2 * ξ) ≤ C' * (1 + Cm * ξ) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hC'0
      have h2 : ξ * A ^ 2 ≤ Cm * ξ * R ^ v' * A ^ 2 := by
        have : ξ * A ^ 2 * 1 ≤ ξ * A ^ 2 * (Cm * R ^ v') :=
          mul_le_mul_of_nonneg_left (by nlinarith) hAA
        nlinarith
      linarith
    have hCC2 : C' / (1 - ξ) + K * R ^ v' * u₂ ≤
        C' * (1 + Cm * ξ) + Cm * ξ * R ^ v' * A ^ 2 := by
      have h1 : C' * (1 + 2 * ξ) ≤ C' * (1 + Cm * ξ) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hC'0
      have h2 : K * R ^ v' * u₂ ≤ Cm * ξ * R ^ v' * A ^ 2 := by
        have hKR : 0 ≤ K * R ^ v' := by positivity
        calc K * R ^ v' * u₂ ≤ Cm * R ^ v' * (ξ * A ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hCmK (by positivity)) hu2' hu2
                (by positivity)
          _ = Cm * ξ * R ^ v' * A ^ 2 := by ring
      linarith
    unfold TerminalEnd
    refine And.intro ?_ (fun x₀ a b ha hb => ?_)
    · have h := jr_mixLe_add hcd' (jr_mixLe_measure hcd hcd' hρ0 hρ hTE1) hM1
      rw [add_sub_cancel] at h
      exact jr_mixLe_mono hcd' h hCC1
    · rw [hh'] at ha hb
      have hrho : ∀ x, rhoSet d' x (rect x₀ a b) = rhoSet d x (rect x₀ a b) :=
        fun x => jr_rhoSet_congr hh' x _
      simp only [hrho]
      set I := rect x₀ a b with hI
      set DI : Matrix (Site l) (Site l) ℂ :=
        diagonal (fun x => (((1 + rhoSet d x I) ^ v' : ℝ) : ℂ)) with hDI
      have hsplit : DI * d'.C * restr I = DI * d.C * restr I + DI * (d'.C - d.C) * restr I := by
        rw [Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]
      rw [hsplit]
      have hfirst := jr_mixLe_measure hcd hcd' hρ0 hρ (hTE2 x₀ a b ha hb)
      have hsecond : MixLe d'.mass (DI * (d'.C - d.C) * restr I) (K * R ^ v' * u₂) := by
        rcases I.eq_empty_or_nonempty with hI0 | hI0
        · have : restr I = 0 := by
            simp [restr, hI0]
          rw [this, Matrix.mul_zero]
          exact jr_mixLe_zero hcd' (by positivity)
        · set Λ : Site l → ℝ := fun x =>
            (1 + rhoSet d x I) ^ v' / Real.exp (q * (rhoSet d x I / R) ^ bS) with hΛ
          have hΛ0 : ∀ x, 0 ≤ Λ x := fun x => by
            have := jr_rhoSet_nonneg d x I
            positivity
          have hΛK : ∀ x, |Λ x| ≤ K * R ^ v' := fun x => by
            rw [abs_of_nonneg (hΛ0 x)]
            exact jr_poly_ratio hR hK (jr_rhoSet_nonneg d x I)
          have hN := hM2 I hI0
          have := jr_mixLe_diag hcd' (by positivity) Λ hΛK hN
          have hdiag : diagonal (fun x => ((Λ x : ℝ) : ℂ)) * setWeight d q bS R I = DI := by
            rw [setWeight, diagonal_mul_diagonal, hDI]
            congr 1
            funext x
            rw [← Complex.ofReal_mul]
            congr 1
            simp only [hΛ]
            field_simp
          have e : DI * (d'.C - d.C) * restr I =
              diagonal (fun x => ((Λ x : ℝ) : ℂ)) *
                (setWeight d q bS R I * (d'.C - d.C) * restr I) := by
            rw [← hdiag]
            simp only [Matrix.mul_assoc]
          rw [e]
          exact this
      exact jr_mixLe_mono hcd' (jr_mixLe_add hcd' hfirst hsecond) hCC2
  · -- the fourth column
    intro hBA hξb x
    have hΔ := hW24 x
    have h2 : wNorm 4 d'.mass (colY d' x - colY d x) ≤
        wNorm 4 d'.mass (setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) := by
      have := jr_wNorm_le (p := 4) (c := d'.mass) (c' := d'.mass) (by norm_num) hcd' hcd'
        (K := 1) zero_le_one (u := colY d' x - colY d x)
        (v := setWeight d q bS R {x} *ᵥ (colY d' x - colY d x)) (fun a => by
          rw [jr_setWeight_norm]
          have h1 := jr_wt_ge_one d (bS := bS) hq.le hR0 a {x}
          have hpos : 0 ≤ d'.mass a ^ (1 / 4 - 1 / 2 : ℝ) := Real.rpow_nonneg (hcd' a).le _
          have hN := norm_nonneg ((colY d' x - colY d x) a)
          nlinarith [mul_nonneg (mul_nonneg hpos hN) (sub_nonneg.2 h1)])
      simpa using this
    have h3 : ξ * A ≤ 𝔟 ^ (-bjExp) * A := mul_le_mul_of_nonneg_right hξb hA.le
    have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hBA
    have e1 : (A ^ 4) ^ (1 / 4 : ℝ) = A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
      norm_num
    have e2 : (𝔟 ^ (-bjExp)) ^ (1 / 4 : ℝ) = 𝔟 ^ (-bjExp / 4) := by
      rw [← Real.rpow_mul h𝔟.le]
      ring_nf
    have h4 : 𝔟 ^ (-bjExp / 4) * A ≤ B ^ (1 / 4 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hBA (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [Real.mul_rpow (by positivity) (by positivity), e1, e2] at this
    have e3 : 𝔟 ^ (-bjExp) = 𝔟 ^ (-(3 * bjExp / 4)) * 𝔟 ^ (-bjExp / 4) := by
      rw [← Real.rpow_add h𝔟]
      ring_nf
    calc wNorm 4 d'.mass (colY d' x - colY d x) ≤ ξ * A := h2.trans hΔ
      _ ≤ 𝔟 ^ (-bjExp) * A := h3
      _ = 𝔟 ^ (-(3 * bjExp / 4)) * (𝔟 ^ (-bjExp / 4) * A) := by rw [e3]; ring
      _ ≤ 𝔟 ^ (-(3 * bjExp / 4)) * B ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h𝔟.le _)

end Anderson2D.Stage
