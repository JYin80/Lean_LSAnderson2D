module

public import Anderson2D.Stage.RowNode

/-!
# The barrier of the column moment along the stages

The line `J₀ ≤ B` of (14.2) [wa:ordinary] at every node of a stage and at the incoming state of
every join of the `ℰ`-process (§14.1, Proposition 8 [wa:prop]): the drift of the
column moment `X_x = ‖Y_x‖⁴_{4,c}/B` from (8.4) [eq-A11-11-429] on the base `H₀`, with the
bound on `E_b` from (13.8) [cl:mixed] and the bounds (8.1)–(8.2) of the warm inverse, the
barrier along a stage, the jumps at the joins and the start at the first join.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Norms and derivatives -/

/-- `‖x‖_{p,c} = (Σ (c^{1/p − 1/2}|x|)^p)^{1/p}`. -/
private theorem rowBarrier_wNorm_eq {p : ℝ} (hp : 0 < p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) :
    wNorm p c x = (∑ a, (c a ^ (1 / p - 1 / 2) * ‖x a‖) ^ p) ^ (1 / p) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
  congr 2
  field_simp

/-- `‖x‖_{p,c} ≥ 0`. -/
private theorem rowBarrier_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Comparison of two counting-vector norms from a pointwise bound of the terms. -/
private theorem rowBarrier_wNorm_cmp {p : ℝ} (hp : 0 < p) {c c' : Site l → ℝ} {k : ℝ} (hk : 0 ≤ k)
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
private theorem rowBarrier_wNorm_add {p : ℝ} (hp : 1 ≤ p) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (u v : Site l → ℂ) : wNorm p c (u + v) ≤ wNorm p c u + wNorm p c v := by
  have hp0 : 0 < p := by linarith
  rw [rowBarrier_wNorm_eq hp0 hc, rowBarrier_wNorm_eq hp0 hc, rowBarrier_wNorm_eq hp0 hc]
  have h := Real.Lp_add_le Finset.univ (fun a => c a ^ (1 / p - 1 / 2) * ‖u a‖)
    (fun a => c a ^ (1 / p - 1 / 2) * ‖v a‖) hp
  have e : ∀ f : Site l → ℝ, (∀ a, 0 ≤ f a) → ∀ a, |f a| = f a := fun f hf a => abs_of_nonneg (hf a)
  have h1 : ∀ a, 0 ≤ c a ^ (1 / p - 1 / 2) * ‖u a‖ := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  have h2 : ∀ a, 0 ≤ c a ^ (1 / p - 1 / 2) * ‖v a‖ := fun a =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)
  simp only [e _ h1, e _ h2] at h
  have h3 : ∀ a, 0 ≤ c a ^ (1 / p - 1 / 2) * ‖u a‖ + c a ^ (1 / p - 1 / 2) * ‖v a‖ := fun a =>
    add_nonneg (h1 a) (h2 a)
  simp only [abs_of_nonneg (h3 _)] at h
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)) _) ?_
    (by positivity)) h
  refine Finset.sum_le_sum fun a _ => Real.rpow_le_rpow (mul_nonneg
    (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)) ?_ hp0.le
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (hc a).le _)

/-- The Euclidean norm: `‖x‖_{2,c} = (Σ|x|²)^{1/2}`. -/
private theorem rowBarrier_wNorm_two (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  norm_num

/-- `∂^n(cf) = c∂^nf` for a nonzero complex constant `c`. -/
private theorem rowBarrier_iter_mul {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (c : ℂ) (hc : c ≠ 0) (f : E' → ℂ) (n : ℕ) (x : E') (v : Fin n → E') :
    iteratedFDeriv ℝ n (fun y => c * f y) x v = c * iteratedFDeriv ℝ n f x v := by
  have h := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
    (Units.mk0 c hc)).iteratedFDeriv_comp_left (f := f) (x := x) (i := n)
  have e : (⇑(ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) (Units.mk0 c hc)) ∘ f) =
      fun y => c * f y := by
    funext y
    simp [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def]
  rw [e] at h
  rw [h]
  simp [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def]

/-- `∂(cf) = c∂f` for a complex constant `c`. -/
private theorem rowBarrier_fd_mul {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (c : ℂ) (f : E' → ℂ) (x v : E') :
    fderiv ℝ (fun y => c * f y) x v = c * fderiv ℝ f x v := by
  have e : (fun y => c * f y) = c • f := by
    funext y
    simp
  rw [e, fderiv_const_smul_field]
  simp

/-- The generator of §5 is linear in a nonzero constant factor: `𝓛(cF) = c𝓛F`. -/
private theorem rowBarrier_gen_mul (γ : ℝ) (c : ℂ) (hc : c ≠ 0)
    (F : (Site l → ℝ) × ℝ → ℂ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun q => c * F q) p = c * gen γ F p := by
  unfold gen
  rw [deriv_const_mul_field]
  simp only [rowBarrier_iter_mul c hc (fun Z => F (Z, p.2)), ← Finset.mul_sum]
  ring

/-! ### The base data at the mass scale `(γY)⁻¹` -/

section Obs

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}

/-- `‖w‖_{4,c}⁴ = ∑ |w|⁴/c` for `c ≥ 0`. -/
private theorem rowBarrier_w4 {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (w : Site l → ℂ) :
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

/-- `c_a = γYβy_a²` for the base data. -/
private theorem rowBarrier_mass {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ)
    (w : Site l → ℂ) (a : Site l) :
    (baseData H0 E γ Y q w).mass a = γ * Y * remVar γ q.2 * (w a).im ^ 2 := by
  simp only [RespData.mass, RespData.h, RespData.y, baseData, Complex.div_ofReal_im]
  field_simp


/-- The base data of a branch and its data at the mass scale `N = (γY)⁻¹` have the same `𝔪`,
masses, response matrix and `𝒬`. -/
private theorem rowBarrier_data {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ) :
    (baseData H0 E γ Y q (ν q)).m = (branchData' H0 (1 / (γ * Y)) E γ ν q).m ∧
    (∀ a, (baseData H0 E γ Y q (ν q)).mass a =
      (branchData' H0 (1 / (γ * Y)) E γ ν q).mass a) ∧
    (baseData H0 E γ Y q (ν q)).C = (branchData' H0 (1 / (γ * Y)) E γ ν q).C ∧
    (baseData H0 E γ Y q (ν q)).Qd = (branchData' H0 (1 / (γ * Y)) E γ ν q).Qd := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  refine ⟨rfl, fun a => ?_, ?_, ?_⟩
  · rw [rowBarrier_mass hγ hY]
    simp only [RespData.mass, RespData.h, RespData.y, branchData']
    field_simp
  · ext a b
    have hs : (Real.sqrt Y : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hY).ne'
    have hss : (Real.sqrt Y : ℂ) * (Real.sqrt Y : ℂ) = (Y : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hY.le
    simp only [RespData.C, RespData.y, baseData, branchData', Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.div_ofReal_im, Real.sqrt_div' _ hY.le]
    push_cast
    field_simp
    rw [sq (Real.sqrt Y : ℂ), hss]
    ring
  · ext a b
    simp only [RespData.Qd, RespData.y, baseData, branchData', Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.div_ofReal_im]
    rw [div_div_div_cancel_right₀ hY.ne']
    push_cast
    field_simp


/-- `‖Y_x‖⁴_{4,c}` of the base data is the column moment with `q = 2` and `b = 1` of its data at
the mass scale `(γY)⁻¹`. -/
private theorem rowBarrier_w4_colY {Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ)
    (a : Site l) :
    wNorm 4 (baseData H0 E γ Y q (ν q)).mass (Stage.colY (baseData H0 E γ Y q (ν q)) a) ^ 4 =
      Warm.colY (branchData' H0 (1 / (γ * Y)) E γ ν q) 2 (fun _ => 1) a := by
  obtain ⟨hm, hmass, hC, -⟩ := rowBarrier_data (H0 := H0) (E := E) (ν := ν) hγ hY q
  have h0 : ∀ z, 0 ≤ (baseData H0 E γ Y q (ν q)).mass z := fun z => by
    rw [rowBarrier_mass hγ hY]
    have : 0 ≤ remVar γ q.2 := mul_nonneg hγ.le (Real.exp_pos _).le
    positivity
  rw [rowBarrier_w4 h0]
  unfold Warm.colY
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [one_pow, mul_one, show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
    div_eq_inv_mul, hmass z]
  have e : Stage.colY (baseData H0 E γ Y q (ν q)) a z =
      colZ (branchData' H0 (1 / (γ * Y)) E γ ν q) a z := by
    simp only [Stage.colY, colZ, hm, hmass a, hC]
  rw [e]

end Obs

/-- `‖𝒮‖_{L²(c)}` does not change under a positive multiple of the masses. -/
private theorem rowBarrier_invBound_scale {d d' : RespData l} {C₀ t : ℝ} (ht : 0 < t)
    (hQd : d'.Qd = d.Qd) (hmass : ∀ a, d'.mass a = t * d.mass a) (h : InvBound d C₀) :
    InvBound d' C₀ := by
  have hS : d'.S = d.S := by rw [RespData.S, RespData.S, hQd]
  refine ⟨hQd ▸ h.1, fun f => ?_⟩
  have h2 := mul_le_mul_of_nonneg_left (h.2 f) ht.le
  have e : ∀ w : Site l → ℂ, ∑ a, d'.mass a * ‖w a‖ ^ 2 = t * ∑ a, d.mass a * ‖w a‖ ^ 2 := by
    intro w
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hmass a, mul_assoc]
  rw [hS, e, e, show C₀ ^ 2 * (t * ∑ a, d.mass a * ‖f a‖ ^ 2) =
    t * (C₀ ^ 2 * ∑ a, d.mass a * ‖f a‖ ^ 2) by ring]
  exact h2

/-! ### The bound on `E_b` and the drift of the column moment -/

omit [NeZero l] in
/-- `H₀ + diag Z` is Hermitian for a real symmetric `H₀`. -/
private theorem rowBarrier_herm {H0 : Matrix (Site l) (Site l) ℂ} (hRS : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hRS.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- `H₀ + diag Z` has real entries for a real symmetric `H₀`. -/
private theorem rowBarrier_real {H0 : Matrix (Site l) (Site l) ℂ} (hRS : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im, hRS.2, zero_add]
  by_cases hxz : x = z
  · subst hxz
    rw [diagonal_apply_eq, Complex.ofReal_im]
  · rw [diagonal_apply_ne _ hxz, Complex.zero_im]

/-- The bound on `E_b` of (8.3) for `q = 2`, `b = 1` at a positive root with `‖𝒮‖ ≤ C₀`, an
analytic gap and `J₀ ≤ T`: `E_b ≤ C_E(1 + log M)ε^{1/3}`, `ε = J₀/𝔪`, from (13.8) [cl:mixed]
and the bounds (8.1)–(8.2) of the warm inverse. -/
private theorem rowBarrier_colE (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ CE : ℝ, 1 ≤ CE ∧ ∀ (l : ℕ) [NeZero l] (H : Matrix (Site l) (Site l) ℂ) (E M T q : ℝ)
      (d : RespData l), H.IsHermitian → (∀ x z, (H x z).im = 0) → 0 < d.β → 0 < d.m → 1 < M →
      IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ → InvBound d C₀ →
      PolySize d M a → 0 ≤ q → q < 1 → AnalyticGap (analyticQ d.G d.β) q → 0 < T →
      d.J 0 ≤ T → ∀ x, colE d 2 (fun _ => 1) x T ≤
        CE * (1 + Real.log M) * (d.J 0 / d.m) ^ (1 / 3 : ℝ) := by
  obtain ⟨_Cm, -, hmix⟩ := cl_mixed
  obtain ⟨Cw, hCw, hwi⟩ := warm_inverse C₀ a hC₀ ha
  have hsC := Real.sqrt_nonneg Cw
  refine ⟨2 * (2 * Cw + Real.sqrt Cw) + 1, by linarith, ?_⟩
  intro l _ H E M T q d hH hHr hβ hm hM hν hG hIB hPS hq0 hq1 hgap hT hJT x
  obtain ⟨hsym, -, -, -, -, hmk, hmass, -, -, -⟩ :=
    resp_markov hH hHr d hm hβ hν hG (q := q) ⟨hq0, hq1⟩ hgap
  have hc : ∀ a, 0 < d.mass a := fun a => (hmass a).1
  have hCsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    have := congrFun (congrFun hsym a) b
    rwa [transpose_apply] at this
  obtain ⟨hu, -, -, -, -, hv, hB⟩ := hwi l H E M d hH hHr hβ hm hM hν hG hIB hPS
  have h4 := (hmix l H E d hH hHr hβ hm hν hG).1
  set ε := d.J 0 / d.m with hεdef
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (by simp)) (sq_nonneg _)
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM.le
  set z := colZ d x with hzdef
  -- the Euclidean norm of the column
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
    exact Finset.sum_congr rfl fun b _ => by rw [hCsym]
  have hz : ∑ y, ‖z y‖ ^ 2 = 1 := by
    have hpos : 0 < d.m * d.mass x := mul_pos hm (hc x)
    have e : ∀ y, ‖z y‖ ^ 2 = ‖d.C y x‖ ^ 2 / (d.m * d.mass x) := fun y => by
      simp only [hzdef, colZ, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hpos.le]
    simp only [e, ← Finset.sum_div, hcol x]
    exact div_self hpos.ne'
  -- `‖Cw‖_{4,c} ≤ κ‖w‖₂`
  set κ : ℝ := (2 * d.m * ε ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) with hκdef
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (by positivity) _
  have hκ4 : κ ^ 4 = 2 * d.m * ε ^ (1 / 3 : ℝ) := by
    rw [hκdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hC4 : ∀ w : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ w) ≤
      κ * Real.sqrt (∑ y, ‖w y‖ ^ 2) := by
    intro w
    have h1 := h4 w
    rw [rowBarrier_wNorm_two] at h1
    have h0 := rowBarrier_wNorm_nonneg 4 hc (d.C *ᵥ w)
    refine (pow_le_pow_iff_left₀ h0 (mul_nonneg hκ0 (Real.sqrt_nonneg _))
      (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, hκ4]
    exact h1
  -- the field part
  have hVz : Real.sqrt (∑ y, ‖(d.Vc *ᵥ z) y‖ ^ 2) ≤
      2 * Cw * (1 + Real.log M) * Real.sqrt ε := by
    have e : d.Vc *ᵥ z = (fun y => d.v y * z y) + (d.B *ᵥ z) := by
      funext y
      simp [RespData.Vc, add_mulVec, mulVec_diagonal]
    rw [e, ← rowBarrier_wNorm_two d.mass]
    refine (rowBarrier_wNorm_add (le_refl 2 |>.trans' (by norm_num)) hc _ _).trans ?_
    have h1 : wNorm 2 d.mass (fun y => d.v y * z y) ≤ Cw * (1 + Real.log M) * Real.sqrt ε := by
      rw [rowBarrier_wNorm_two]
      have h2 : ∑ y, ‖d.v y * z y‖ ^ 2 ≤
          (Cw * (1 + Real.log M) * Real.sqrt ε) ^ 2 * ∑ y, ‖z y‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv y) 2)
          (sq_nonneg _)
      rw [hz, mul_one] at h2
      refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
      exact Real.sqrt_sq (by positivity)
    have h3 : wNorm 2 d.mass (d.B *ᵥ z) ≤ Cw * Real.sqrt ε := by
      have h5 := hB (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl (by norm_num)
        (fun y => by simp [hcol y]) (fun y => by simp [hcol y]) z
      simp only [Complex.ofReal_one, one_mul, div_one] at h5
      refine h5.trans (le_of_eq ?_)
      rw [rowBarrier_wNorm_two, hz, Real.sqrt_one]
      ring
    have h6 : Cw * Real.sqrt ε ≤ Cw * (1 + Real.log M) * Real.sqrt ε := by
      have := mul_nonneg (mul_nonneg hCw.le (Real.sqrt_nonneg ε)) hlogM
      nlinarith
    linarith
  -- the noise part
  have hUz : ∑ j, ∑ y, ‖d.u j y * z y‖ ^ 2 ≤ Cw * ε := by
    rw [Finset.sum_comm]
    calc ∑ y, ∑ j, ‖d.u j y * z y‖ ^ 2 = ∑ y, ‖z y‖ ^ 2 * ∑ j, ‖d.u j y‖ ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow, mul_comm]
      _ ≤ ∑ y, ‖z y‖ ^ 2 * (Cw * ε) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (sq_nonneg _)
      _ = Cw * ε := by rw [← Finset.sum_mul, hz, one_mul]
  have hU4 : Real.sqrt (∑ j, wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2) ≤
      κ * Real.sqrt Cw * Real.sqrt ε := by
    have h1 : ∑ j, wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2 ≤
        κ ^ 2 * (Cw * ε) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hUz (sq_nonneg κ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 := hC4 (fun y => d.u j y * z y)
      have h3 := rowBarrier_wNorm_nonneg 4 hc (d.C *ᵥ fun y => d.u j y * z y)
      calc wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2 ≤
          (κ * Real.sqrt (∑ y, ‖d.u j y * z y‖ ^ 2)) ^ 2 := pow_le_pow_left₀ h3 h2 2
        _ = κ ^ 2 * ∑ y, ‖d.u j y * z y‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun y _ => sq_nonneg _)]
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ0, Real.sqrt_mul hCw.le, mul_assoc]
  -- the power of `T`
  have hkey : T ^ (-(1 / 4 : ℝ)) * κ * Real.sqrt ε ≤ 2 * ε ^ (1 / 3 : ℝ) := by
    have hT4 : (T ^ (-(1 / 4 : ℝ))) ^ 4 = T⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
      norm_num
      exact Real.rpow_neg_one T
    have hs4 : (Real.sqrt ε) ^ 4 = ε ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hε0]
    have he3 : (ε ^ (1 / 3 : ℝ)) ^ 3 = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0]
      norm_num
    have hmε : d.m * ε ≤ T := by
      rw [hεdef, mul_div_cancel₀ _ hm.ne']
      exact hJT
    have hA0 : 0 ≤ T ^ (-(1 / 4 : ℝ)) * κ * Real.sqrt ε :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hT.le _) hκ0) (Real.sqrt_nonneg _)
    have he0 : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε0 _
    refine (pow_le_pow_iff_left₀ hA0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, mul_pow, hT4, hκ4, hs4, mul_pow]
    set u := ε ^ (1 / 3 : ℝ) with hu
    have hε : ε = u ^ 3 := he3.symm
    have h1 : d.m * u ^ 3 / T ≤ 1 := by
      rw [div_le_one hT, ← hε]
      exact hmε
    have h2 : T⁻¹ * (2 * d.m * u) * ε ^ 2 = 2 * u ^ 4 * (d.m * u ^ 3 / T) := by
      rw [hε]
      field_simp
    rw [h2]
    have hu4 : 0 ≤ u ^ 4 := by positivity
    nlinarith
  -- assembly
  unfold colE
  simp only [Complex.ofReal_one, one_mul]
  rw [show (2 * ((2 : ℕ) : ℝ)) = 4 by norm_num, show (-(1 / (4 : ℝ))) = -(1 / 4 : ℝ) by norm_num]
  have hTp := Real.rpow_nonneg hT.le (-(1 / 4 : ℝ))
  have hV := hC4 (d.Vc *ᵥ z)
  have hsum : wNorm 4 d.mass (d.C *ᵥ (d.Vc *ᵥ z)) +
      Real.sqrt (∑ j, wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2) ≤
      κ * Real.sqrt ε * (2 * Cw + Real.sqrt Cw) * (1 + Real.log M) := by
    have h1 := mul_le_mul_of_nonneg_left hVz hκ0
    have h2 : κ * Real.sqrt Cw * Real.sqrt ε ≤
        κ * Real.sqrt ε * Real.sqrt Cw * (1 + Real.log M) := by
      have := mul_nonneg (mul_nonneg hκ0 (Real.sqrt_nonneg ε)) hsC
      nlinarith
    nlinarith
  calc T ^ (-(1 / 4 : ℝ)) * (wNorm 4 d.mass (d.C *ᵥ (d.Vc *ᵥ z)) +
        Real.sqrt (∑ j, wNorm 4 d.mass (d.C *ᵥ fun y => d.u j y * z y) ^ 2))
      ≤ T ^ (-(1 / 4 : ℝ)) * (κ * Real.sqrt ε * (2 * Cw + Real.sqrt Cw) * (1 + Real.log M)) :=
        mul_le_mul_of_nonneg_left hsum hTp
    _ = (T ^ (-(1 / 4 : ℝ)) * κ * Real.sqrt ε) * (2 * Cw + Real.sqrt Cw) *
          (1 + Real.log M) := by ring
    _ ≤ (2 * ε ^ (1 / 3 : ℝ)) * (2 * Cw + Real.sqrt Cw) * (1 + Real.log M) := by
        gcongr
    _ ≤ (2 * (2 * Cw + Real.sqrt Cw) + 1) * (1 + Real.log M) * ε ^ (1 / 3 : ℝ) := by
        have := Real.rpow_nonneg hε0 (1 / 3 : ℝ)
        nlinarith

/-- The drift of the column moment `X_x = ‖Y_x‖⁴_{4,c}/B` at a point of a branch of positive roots
(§14.1): (8.4) [eq-A11-11-429] on the base `H₀` with `q = 2`, `b = 1` and the constant
`T = B`, the bound (13.15) [cl:inj] of the term `𝓘` with `θ = 1/121`, and the bound on `E_b`:
`𝓛X ≤ −(115/121)X + 363C_P²/B + K₂(1 + log M)²ε^{1/3}`. -/
private theorem rowBarrier_drift (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (N E γ M B q CP ϵ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ) (x : Site l),
      RealSym H0 → 0 < γ → 0 < N → 1 < M → IsBranch' H0 E γ ν U → p ∈ U →
      InvBound (branchData' H0 N E γ ν p) C₀ → PolySize (branchData' H0 N E γ ν p) M a →
      0 ≤ q → q < 1 → AnalyticGap (analyticQ (branchData' H0 N E γ ν p).G
        (branchData' H0 N E γ ν p).β) q →
      0 < B → (branchData' H0 N E γ ν p).J 0 ≤ B → B ≤ N → 0 ≤ ϵ → ϵ ≤ 1 / 242 →
      242 * CP ^ 2 ≤ B →
      (∀ f : Site l → ℝ, fieldNorm 2 (branchData' H0 N E γ ν p).mass
        (pKer (branchData' H0 N E γ ν p) *ᵥ f) ≤
          CP * fieldNorm 1 (branchData' H0 N E γ ν p).mass f +
            ϵ * fieldNorm 2 (branchData' H0 N E γ ν p).mass f) →
      (gen γ (fun p' => ((Warm.colY (branchData' H0 N E γ ν p') 2 (fun _ => 1) x / B : ℝ) : ℂ))
        p).re ≤
        -(115 / 121) * (Warm.colY (branchData' H0 N E γ ν p) 2 (fun _ => 1) x / B) +
          363 * CP ^ 2 / B +
          K₂ * (1 + Real.log M) ^ 2 * ((branchData' H0 N E γ ν p).J 0 / N) ^ (1 / 3 : ℝ) := by
  obtain ⟨Cst, hCst, hbc⟩ := base_column C₀ a 2 2 (Or.inr rfl) hC₀ ha
  obtain ⟨CE, hCE, hcE⟩ := rowBarrier_colE C₀ a hC₀ ha
  refine ⟨Cst * (CE + CE ^ 2 + 1), by positivity, ?_⟩
  intro l _ H0 N E γ M B q CP ϵ ν U p x hRS hγ hN hM hbr hp hIB hPS hq0 hq1 hgap hB hJB hBN
    hϵ0 hϵ hCPB hsm
  set d := branchData' H0 N E γ ν p with hd
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hm : 0 < d.m := hN
  have hroot : IsPositiveRoot (respHam' H0 p.1) E d.β d.ν := hbr.2.2 p hp
  have hherm := rowBarrier_herm hRS p.1
  have hreal := rowBarrier_real hRS p.1
  have hG : d.G = (fieldPencil (respHam' H0 p.1) E d.β d.ν)⁻¹ := rfl
  obtain ⟨hsym, -, -, -, -, hmk, hmass, -, -, -⟩ :=
    resp_markov hherm hreal d hm hβ hroot hG (q := q) ⟨hq0, hq1⟩ hgap
  have hc : ∀ a, 0 < d.mass a := fun a => (hmass a).1
  have hCsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    have := congrFun (congrFun hsym a) b
    rwa [transpose_apply] at this
  have hDsym : ∀ a b, d.D b a = d.D a b := fun a b => by
    simp only [RespData.D, hCsym a b]
    ring
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b => by
    have := hc a
    have := hc b
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hzsq : ∀ y, ‖colZ d x y‖ ^ 2 = d.mass y * d.D x y := by
    intro y
    have hcx := hc x
    have hcy := hc y
    simp only [colZ, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (mul_nonneg hm.le hcx.le), RespData.D, hCsym x y]
    field_simp
  have hcol : Warm.colY d 2 (fun _ => 1) x = ∑ y, d.mass y * d.D x y ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcy := hc y
    rw [one_pow, mul_one, show (1 - ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
      pow_mul, hzsq y]
    field_simp
  have hJrow : ∑ y, d.mass y * d.D x y ^ 2 ≤ d.J 0 := by
    have h := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove x
    simpa only [RespData.J, mul_zero, pow_zero, mul_one] using h
  -- the term `𝓘` by (13.15) [cl:inj]
  have hθ : ϵ < 1 / 121 := by linarith
  have hI : colI d 2 (fun _ => 1) x ≤
      1 / 121 * Warm.colY d 2 (fun _ => 1) x + 121 / 2 * CP ^ 2 := by
    have e : colI d 2 (fun _ => 1) x =
        ∑ y, d.mass y * d.D x y * ∑ b, d.P y b * d.D x b := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [one_pow, mul_one, Nat.add_one_sub_one, pow_one]
      rw [hDsym x y]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by rw [hDsym x b]
    have h1 := ord_inj d CP ϵ (1 / 121) hc hϵ0 hθ hsm (fun y => d.D x y)
    have h2 : ∑ y, d.mass y * |d.D x y| = 1 := by
      rw [← hmk x]
      exact Finset.sum_congr rfl fun y _ => by rw [abs_of_nonneg (hD0 x y)]
    rw [h2, one_pow, mul_one] at h1
    have h3 : CP ^ 2 / (4 * (1 / 121 - ϵ)) ≤ 121 / 2 * CP ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have := sq_nonneg CP
      nlinarith
    rw [e, hcol]
    linarith
  have hY0 : 0 ≤ Warm.colY d 2 (fun _ => 1) x := by
    rw [hcol]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hc y).le (sq_nonneg _)
  have hYB : Warm.colY d 2 (fun _ => 1) x ≤ B := hcol ▸ hJrow.trans hJB
  have hKT : Warm.colY d 2 (fun _ => 1) x + colI d 2 (fun _ => 1) x ≤ 2 * B := by
    have := sq_nonneg CP
    nlinarith
  have hbase := hbc l H0 N E γ M 0 0 ν U p (fun _ _ => 1) (fun _ => 0) (fun _ => B) x hRS hγ hN
    hM hbr hp hIB hPS (hJB.trans hBN) (fun _ => zero_le_one)
    (fun _ => hasDerivAt_const p.2 ((1 : ℝ) ^ (2 * 2))) (fun _ => by simp) hB
    (hasDerivAt_const p.2 B) hKT
  have hdr := hbase.1
  rw [← hd] at hdr
  -- the errors
  set ε := d.J 0 / d.m with hεdef
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (by simp)) (sq_nonneg _)
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm.le
  have hε1 : ε ≤ 1 := (div_le_one hm).2 (hJB.trans hBN)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM.le
  have hE := hcE l (respHam' H0 p.1) E M B q d hherm hreal hβ hm hM hroot hG hIB hPS hq0 hq1
    hgap hB hJB x
  set e3 := ε ^ (1 / 3 : ℝ) with he3
  have he30 : 0 ≤ e3 := Real.rpow_nonneg hε0 _
  have he31 : e3 ≤ 1 := Real.rpow_le_one hε0 hε1 (by norm_num)
  have hsq : Real.sqrt (d.J 0 / N) ≤ e3 := by
    change Real.sqrt ε ≤ e3
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (by norm_num) (by norm_num)
  have hE0 : 0 ≤ colE d 2 (fun _ => 1) x B := by
    unfold colE
    refine mul_nonneg (Real.rpow_nonneg hB.le _) (add_nonneg ?_ (Real.sqrt_nonneg _))
    exact rowBarrier_wNorm_nonneg _ hc _
  set L := 1 + Real.log M with hL
  have hL1 : 1 ≤ L := by linarith
  have hE2 : colE d 2 (fun _ => 1) x B ^ 2 ≤ CE ^ 2 * L ^ 2 * e3 := by
    have h1 : colE d 2 (fun _ => 1) x B ^ 2 ≤ (CE * L * e3) ^ 2 := pow_le_pow_left₀ hE0 hE 2
    have h2 : e3 ^ 2 ≤ e3 := by nlinarith
    calc colE d 2 (fun _ => 1) x B ^ 2 ≤ (CE * L * e3) ^ 2 := h1
      _ = CE ^ 2 * L ^ 2 * e3 ^ 2 := by ring
      _ ≤ CE ^ 2 * L ^ 2 * e3 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hErr : colE d 2 (fun _ => 1) x B + colE d 2 (fun _ => 1) x B ^ 2 +
      (1 + Real.log M) * Real.sqrt (d.J 0 / N) ≤ (CE + CE ^ 2 + 1) * L ^ 2 * e3 := by
    have h1 : CE * L * e3 ≤ CE * L ^ 2 * e3 := by
      have : L ≤ L ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ CE)
      nlinarith
    have h2 : L * Real.sqrt (d.J 0 / N) ≤ L ^ 2 * e3 := by
      have : L ≤ L ^ 2 := by nlinarith
      calc L * Real.sqrt (d.J 0 / N) ≤ L * e3 := mul_le_mul_of_nonneg_left hsq (by linarith)
        _ ≤ L ^ 2 * e3 := mul_le_mul_of_nonneg_right this he30
    have h3 : (1 + Real.log M) * Real.sqrt (d.J 0 / N) ≤ L ^ 2 * e3 := h2
    linarith
  have hI' : 6 * colI d 2 (fun _ => 1) x / B ≤
      6 / 121 * (Warm.colY d 2 (fun _ => 1) x / B) + 363 * CP ^ 2 / B := by
    have h1 : 6 * colI d 2 (fun _ => 1) x ≤
        6 / 121 * Warm.colY d 2 (fun _ => 1) x + 363 * CP ^ 2 := by linarith
    calc 6 * colI d 2 (fun _ => 1) x / B ≤
        (6 / 121 * Warm.colY d 2 (fun _ => 1) x + 363 * CP ^ 2) / B :=
          div_le_div_of_nonneg_right h1 hB.le
      _ = _ := by ring
  have hdr' : (gen γ (fun p' => ((Warm.colY (branchData' H0 N E γ ν p') 2 (fun _ => 1) x / B :
      ℝ) : ℂ)) p).re ≤ -(Warm.colY d 2 (fun _ => 1) x / B) + 6 * colI d 2 (fun _ => 1) x / B +
        Cst * (colE d 2 (fun _ => 1) x B + colE d 2 (fun _ => 1) x B ^ 2 +
          (1 + Real.log M) * Real.sqrt (d.J 0 / N)) := by
    refine hdr.trans (le_of_eq ?_)
    simp only [zero_div, add_zero, Nat.cast_ofNat]
    ring
  have hC2 := mul_le_mul_of_nonneg_left hErr hCst.le
  have hfin : (d.J 0 / N) ^ (1 / 3 : ℝ) = e3 := rfl
  rw [hfin]
  calc _ ≤ _ := hdr'
    _ ≤ -(115 / 121) * (Warm.colY d 2 (fun _ => 1) x / B) + 363 * CP ^ 2 / B +
        Cst * ((CE + CE ^ 2 + 1) * L ^ 2 * e3) := by linarith
    _ = _ := by ring

/-! ### One node of a stage -/

section NodeX

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The primitive of a node scales with a constant factor of the observable. -/
private theorem rowBarrier_prim_mul (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs)
    (F G : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (c : ℂ) (i : ℕ)
    (h : ∀ Z a b, F i Z a b = c * G i Z a b) (a b : Site l) :
    gridPrimitive g γ F ω i (i + 1) a b = c * gridPrimitive g γ G ω i (i + 1) a b := by
  have e : (fun Z => F i Z a b) = fun Z => c * G i Z a b := funext fun Z => h Z a b
  simp only [gridPrimitive, Nat.Ico_succ_singleton, Finset.sum_singleton, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, e, rowBarrier_fd_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The second-order term of a node scales with a nonzero constant factor of the observable. -/
private theorem rowBarrier_hess_mul (F G : (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (c : ℂ)
    (hc : c ≠ 0) (h : ∀ Z a b, F Z a b = c * G Z a b) (Z : Site l → ℝ) (a b : Site l)
    (w : Site l → ℂ) :
    w ⬝ᵥ (stageHess F Z a b *ᵥ w) - (stageHess F Z a b).trace =
      c * (w ⬝ᵥ (stageHess G Z a b *ᵥ w) - (stageHess G Z a b).trace) := by
  have e : stageHess F Z a b = c • stageHess G Z a b := by
    ext y y'
    have e1 : (fun Z' => F Z' a b) = fun Z' => c * G Z' a b := funext fun Z' => h Z' a b
    simp only [stageHess, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, e1,
      rowBarrier_iter_mul c hc]
  rw [e, smul_mulVec, dotProduct_smul, trace_smul, smul_eq_mul, smul_eq_mul, mul_sub]

/-- `B(s) ≥ B_*` for the cap of (14.1) [wa:caps]. -/
theorem rowBarrier_capB_ge {Bs K 𝔟 s₀ s : ℝ} (hK : 0 < K) (h𝔟 : 0 < 𝔟) :
    Bs ≤ capB Bs K 𝔟 s₀ s := by
  have h1 : 0 ≤ K * 𝔟 ^ (-(dExp / 10)) * Real.exp (-(s - s₀) / 4) :=
    mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg h𝔟.le _)) (Real.exp_pos _).le
  have h2 : 0 ≤ capA K 𝔟 s₀ s := by
    unfold capA
    exact add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hK.le _)
      (Real.rpow_nonneg h𝔟.le _)) (Real.exp_pos _).le) (Real.rpow_nonneg h𝔟.le _)
  have h3 : 0 ≤ 𝔟 ^ (-bjExp) * capA K 𝔟 s₀ s ^ 4 :=
    mul_nonneg (Real.rpow_nonneg h𝔟.le _) (pow_nonneg h2 _)
  unfold capB
  linarith

/-- The column moment of (14.2) [wa:ordinary] normalized by the cap at the frozen time: the last
row observable. -/
def rowBarrier_obs (𝔪 Bs 𝔟 : ℝ) (m : ℂ) : RespData l → RespData l → Matrix (Site l) (Site l) ℂ :=
  fun d₀ d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 /
    capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (Real.log (m.im ^ 2 / (𝔪 * d₀.β))) : ℝ) : ℂ)

/-- The normalized column moment is the last row observable. -/
theorem rowBarrier_obs_mem (𝔪 Bs 𝔟 : ℝ) (m : ℂ) (jstar : ℕ) :
    rowBarrier_obs (l := l) 𝔪 Bs 𝔟 m ∈ rowObs' (l := l) 𝔪 Bs 𝔟 m jstar :=
  List.mem_append_right _ (List.mem_singleton_self _)

end NodeX

/-- At a positive solution, `‖Y_x‖⁴_{4,c} = ∑_b c_b D_{xb}²`, the row sum of (5.10) whose supremum
is `J₀`. -/
theorem rowBarrier_w4_D (d : RespData l) (hd : RootState d) (x : Site l) :
    wNorm 4 d.mass (Stage.colY d x) ^ 4 = ∑ b, d.mass b * d.D x b ^ 2 := by
  obtain ⟨-, -, hrev, -, hmass, -⟩ := field_markov d hd
  have hm := hd.2.1
  have hDs : ∀ a b, d.D b a = d.D a b := fun a b => by
    have h1 := hrev a b
    simp only [RespData.P] at h1
    have ha := hmass a
    have hb := hmass b
    have h2 : d.mass a * d.mass b * (d.D b a - d.D a b) = 0 := by linarith
    have h3 : d.mass a * d.mass b ≠ 0 := by positivity
    have := (mul_eq_zero.1 h2).resolve_left h3
    linarith
  rw [rowBarrier_w4 (fun a => (hmass a).le)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show d.D x z = d.D z x from hDs z x]
  have hx := hmass x
  have hz := hmass z
  have hs : Real.sqrt (d.m * d.mass x) ^ 4 = (d.m * d.mass x) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  simp only [Stage.colY, RespData.D, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, hs]
  field_simp

open Filter Topology in
/-- The drift of the column moment at a node of the run of stage `r` with the ordinary condition
(§14.1): `Re 𝓛‖Y_x‖⁴_{4,c}/B ≤ −(115/121)X_x + 363C_P²/B + K₂(1 + log 𝔪)²𝔟^{−d/36}`, from
(8.4) [eq-A11-11-429], (13.15) [cl:inj] and the bound on `E_b`, with `X_x = ‖Y_x‖⁴_{4,c}/B` and
`B = B(s_i)` of (14.1) [wa:caps]. -/
theorem rowBarrier_nodeDrift (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
      [∀ k, MeasurableSpace (Ωs k)] {E 𝔪 𝔟 ρ C ϑ cg Cg V CP Bs : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    0 < Bs → ∀ r i : ℕ, k r ≤ i → i < k (r + 1) → gridTime g i ≤ 60 * Real.log 𝔪 →
      stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i → 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242 →
      242 * CP ^ 2 ≤ capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) → ∀ x : Site l,
      (genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
          (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ))
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0))
          (gridX g (1 / 𝔪) i ω, gridTime g i) x x).re /
          capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) ≤
        -(115 / 121) * (wNorm 4 (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass
            (Stage.colY (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) x) ^ 4 /
            capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) +
          363 * CP ^ 2 / capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) +
          K₂ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) := by
  obtain ⟨K₂, hK₂, hdr⟩ := rowBarrier_drift (4 / 3) (1 * (2 * B₀ + 64)) (by norm_num)
    (by linarith)
  refine ⟨K₂, hK₂, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 ρ C ϑ cg Cg V CP Bs m h g ℰ k ω hs hk hBs r i hji hij ht hord h242 hCPB x
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  obtain ⟨hst, hbd, hstep, -, hRSd, hQ, -, hε, hε0, -⟩ :=
    rowNode_bundle h g ℰ k ω hs hk r i hji hij ht hord
  obtain ⟨hRS, -, -, h𝔪1, hbr, hpU, hinv, hPS⟩ := hst
  set H0 := stageBaseE m.im ℰ ω (r + 1) with hH0
  set ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i with hd
  set B := capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) with hB
  set N : ℝ := 1 / (1 / 𝔪 * m.im) with hN
  set d2 := branchData' H0 N E (1 / 𝔪) ν p with hd2
  have hO : scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m d (gridTime g i) := by
    rw [hd, stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij]
    exact hord.2
  obtain ⟨-, -, -, -, -, hJB, hBm, -, hsm⟩ := hO
  have hbd' : baseData H0 E (1 / 𝔪) m.im p (ν p) = d := hbd
  obtain ⟨hm2, hmass2, hC2, hQd2⟩ := rowBarrier_data (H0 := H0) (E := E) (ν := ν) hγ hY p
  rw [hbd'] at hm2 hmass2 hC2 hQd2
  have hmd : d2.m = d.m := hm2.symm
  have hmassd : d2.mass = d.mass := funext fun a => (hmass2 a).symm
  have hCd : d2.C = d.C := hC2.symm
  have hQdd : d2.Qd = d.Qd := hQd2.symm
  have hmass := (field_markov d hRSd).2.2.2.2.1
  have hm0 : 0 < d.m := hRSd.2.1
  have hN0 : 0 < N := by
    have : N = d.m := hmd
    rw [this]
    exact hm0
  rw [hbd] at hinv hPS
  have hIB : InvBound d2 (4 / 3) :=
    rowBarrier_invBound_scale one_pos hQdd (fun a => by rw [hmassd, one_mul]) hinv
  have hPS2 : PolySize d2 𝔪 (1 * (2 * B₀ + 64)) := by
    obtain ⟨h1, h2, h3, h4⟩ := hPS
    exact ⟨h1, fun y => by rw [hmassd]; exact h2 y, by rw [hmd]; exact h3,
      by rw [hmd]; exact h4⟩
  have hgap : AnalyticGap (analyticQ d2.G d2.β) (1 / 4) := by
    have e : analyticQ d2.G d2.β = analyticQ d.G d.β := by
      rw [← hbd']
      have hY' : (m.im : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
      ext a b
      simp only [hd2, analyticQ, branchData', baseData, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul]
      push_cast
      field_simp
    rw [e]
    exact hQ
  have hJ2 : d2.J 0 = d.J 0 := by
    simp only [RespData.J, RespData.D, mul_zero, pow_zero, mul_one, hmd, hmassd, hCd]
  have h12 : 𝔟 ^ (-(dExp / 12)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h.h𝔟.le (by norm_num [dExp])
  have hBN : B ≤ N := by
    have : N = d.m := hmd
    rw [this]
    exact hBm.trans (mul_le_of_le_one_right hm0.le h12)
  have hB0 : 0 < B := hBs.trans_le (rowBarrier_capB_ge (div_pos h𝔪0 hY) h𝔟0)
  have hϵ0 : 0 ≤ 𝔟 ^ (-(dExp / 10000)) := Real.rpow_nonneg h𝔟0.le _
  have hP : pKer d2 = pKer d := by
    ext a b
    simp only [pKer, RespData.P, RespData.D, Matrix.of_apply, hmd, hmassd, hCd]
  have hsm2 : ∀ f : Site l → ℝ, fieldNorm 2 d2.mass (pKer d2 *ᵥ f) ≤
      CP * fieldNorm 1 d2.mass f + 𝔟 ^ (-(dExp / 10000)) * fieldNorm 2 d2.mass f := fun f => by
    rw [hP, hmassd]
    exact hsm f
  have hev : (fun q => baseObsFn H0 E (1 / 𝔪) m.im ρ
      (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ)) ν₀ q x x) =ᶠ[𝓝 p]
      fun q => ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2 (fun _ => 1) x : ℝ) : ℂ) := by
    filter_upwards [hbr.1.mem_nhds hpU] with q hq
    simp only [baseObsFn, hstep q hq, Option.getD_some, diagonal_apply_eq]
    rw [rowBarrier_w4_colY (H0 := H0) (E := E) (ν := ν) hγ hY q]
  have hgen : genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) m.im ρ
      (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ)) ν₀) p x x =
      gen (1 / 𝔪) (fun q => ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2 (fun _ => 1) x :
        ℝ) : ℂ)) p := by
    simp only [genM, Matrix.of_apply]
    exact loc_gen_congr _ hev
  have hscale : gen (1 / 𝔪) (fun q => ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2
      (fun _ => 1) x / B : ℝ) : ℂ)) p = ((B⁻¹ : ℝ) : ℂ) * gen (1 / 𝔪) (fun q =>
        ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2 (fun _ => 1) x : ℝ) : ℂ)) p := by
    have hc : ((B⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hB0).ne'
    rw [← rowBarrier_gen_mul _ _ hc]
    congr 1
    funext q
    push_cast
    ring
  have H := hdr l H0 N E (1 / 𝔪) 𝔪 B (1 / 4) CP (𝔟 ^ (-(dExp / 10000))) ν
    (stepTestBound_U V ρ p) p x hRS hγ hN0 h𝔪1 hbr hpU hIB hPS2 (by norm_num) (by norm_num) hgap
    hB0 (hJ2 ▸ hJB) hBN hϵ0 h242 hCPB hsm2
  have hcolp : Warm.colY d2 2 (fun _ => 1) x = wNorm 4 d.mass (Stage.colY d x) ^ 4 := by
    rw [← hbd']
    exact (rowBarrier_w4_colY (H0 := H0) (E := E) (ν := ν) hγ hY p x).symm
  have hJN : d2.J 0 / N = d.J 0 / d.m := by
    rw [hJ2]
    rfl
  have h36 : (d2.J 0 / N) ^ (1 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 36)) := by
    rw [hJN]
    refine (Real.rpow_le_rpow hε0 hε (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔟0.le]
    congr 1
    ring
  rw [hscale, hcolp] at H
  rw [hgen, div_eq_inv_mul]
  have e : (((B⁻¹ : ℝ) : ℂ) * gen (1 / 𝔪) (fun q => ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q)
      2 (fun _ => 1) x : ℝ) : ℂ)) p).re = B⁻¹ * (gen (1 / 𝔪) (fun q =>
        ((Warm.colY (branchData' H0 N E (1 / 𝔪) ν q) 2 (fun _ => 1) x : ℝ) : ℂ)) p).re := by
    rw [Complex.re_ofReal_mul]
  rw [e] at H
  have hK := mul_le_mul_of_nonneg_left h36
    (mul_nonneg hK₂.le (sq_nonneg (1 + Real.log 𝔪)))
  linarith


/-! ### One node of a stage in the normalized form -/

/-- Division of a bounded difference by `B > 0`. -/
private theorem rowBarrier_abs_div {w1 w0 τ G P Q B ε : ℝ} (hB : 0 < B)
    (h : |w1 - w0 - τ * G - P - Q| ≤ ε) :
    |w1 / B - w0 / B - τ * (G / B) - B⁻¹ * P - B⁻¹ * Q| ≤ ε / B := by
  have e : w1 / B - w0 / B - τ * (G / B) - B⁻¹ * P - B⁻¹ * Q = (w1 - w0 - τ * G - P - Q) / B := by
    field_simp
  rw [e, abs_div, abs_of_pos hB]
  exact div_le_div_of_nonneg_right h hB.le

section NodeRun

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

/-- The normalized column moment of the row tests at a node `i` of stage `r` is `B(s_i)⁻¹` times
the column moment: the frozen time of the cap is `log(Y²/(𝔪β_i)) = s_i`. -/
theorem rowBarrier_obsFn (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (hk : StrictMono k) (r i : ℕ)
    (hri : k r ≤ i) (hir : i < k (r + 1)) (Z : Site l → ℝ) (a b : Site l) :
    stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (rowBarrier_obs 𝔪 Bs 𝔟 m) i Z a b =
      ((capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i))⁻¹ : ℝ) *
        stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
          (fun _ d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ)) i Z a b :=
    by
  have hlog : Real.log (m.im ^ 2 / (𝔪 * (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).β)) = gridTime g i := by
    rw [← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hri hir]
    change Real.log (m.im ^ 2 / (𝔪 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i)))) = _
    have e2 : m.im ^ 2 / (𝔪 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i))) =
        Real.exp (gridTime g i) := by
      rw [remVar, Real.exp_neg]
      have := Real.exp_pos (gridTime g i)
      field_simp
    rw [e2, Real.log_exp]
  simp only [stageObsFnE, rowBarrier_obs, hlog]
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq]
    push_cast
    ring
  · simp [diagonal_apply_ne _ hab]

/-- One node of the run of stage `r` for the column moment, divided by `B_i = B(s_i)`:
`X_x(i+1)B_{i+1}/B_i − X_x(i) − τ_i Re 𝓛‖Y_x‖⁴/B_i − Re(primitive + second-order term of the
normalized moment)` is at most `(l²)^{−3}τ_i/B_i`. -/
theorem rowBarrier_nodeEq {J : ℕ}
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs (rowNode_C₁ J) (rowNode_A₁ J) jstar m g ℰ k
      ω N j)
    (hBs : 0 < Bs) (r i : ℕ) (hri : k r ≤ i) (hir : i < k (r + 1)) (hin : i < n)
    (ht : gridTime g i ≤ 60 * Real.log 𝔪) (hord : stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) (x : Site l) :
    |wNorm 4 (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)).mass
          (Stage.colY (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)) x) ^ 4 /
          capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) -
        wNorm 4 (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass
          (Stage.colY (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) x) ^ 4 /
          capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) -
        (gridTime g (i + 1) - gridTime g i) *
          ((genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
            (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ))
            ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0))
            (gridX g (1 / 𝔪) i ω, gridTime g i) x x).re /
            capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) -
        (gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (rowBarrier_obs 𝔪 Bs 𝔟 m))
          ω i (i + 1) x x).re -
        (((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
              (rowBarrier_obs 𝔪 Bs 𝔟 m) i) (gridX g (1 / 𝔪) i ω) x x *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (rowBarrier_obs 𝔪 Bs 𝔟 m) i)
              (gridX g (1 / 𝔪) i ω) x x).trace)).re| ≤
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) /
        capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  set B := capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) with hB
  have hB0 : 0 < B := hBs.trans_le (rowBarrier_capB_ge (div_pos h𝔪0 hY) h𝔟0)
  set Xu : RespData l → Matrix (Site l) (Site l) ℂ :=
    fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ) with hXu
  have hX : Xu ∈ baseObs (l := l) J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hn := rowNode_node H r i hri hir hin ht hord hdraw Xu hX x x
  have hc0 : ((B⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 hB0).ne'
  have hF : ∀ Z a b, stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (rowBarrier_obs 𝔪 Bs 𝔟 m) i Z a b =
      ((B⁻¹ : ℝ) : ℂ) * stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (fun _ d => Xu d) i Z a b :=
    fun Z a b => rowBarrier_obsFn h𝔪0 hY H.mono r i hri hir Z a b
  rw [rowBarrier_prim_mul g (1 / 𝔪) ω _ _ _ i hF x x,
    rowBarrier_hess_mul _ _ _ hc0 hF (gridX g (1 / 𝔪) i ω) x x]
  have e : ∀ u v : ℂ, u * (((B⁻¹ : ℝ) : ℂ) * v) = ((B⁻¹ : ℝ) : ℂ) * (u * v) := fun u v => by ring
  rw [e, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hA := (Complex.abs_re_le_norm _).trans hn
  refine rowBarrier_abs_div hB0 ((le_of_eq ?_).trans hA)
  congr 1
  simp only [Complex.sub_re, Complex.re_ofReal_mul, hXu, diagonal_apply_eq, Complex.ofReal_re]

end NodeRun


/-- The constant `K₂` of the drift of the column moment at the nodes (`rowBarrier_nodeDrift`). -/
def rowBarrier_K₂ (B₀ : ℝ) : ℝ :=
  if h : 0 ≤ B₀ then (rowBarrier_nodeDrift B₀ h).choose else 1

/-- The drift bound of the column moment with the constant `rowBarrier_K₂`. -/
theorem rowBarrier_K₂_spec {B₀ : ℝ} (hB₀ : 0 ≤ B₀) : 0 < rowBarrier_K₂ B₀ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
      [∀ k, MeasurableSpace (Ωs k)] {E 𝔪 𝔟 ρ C ϑ cg Cg V CP Bs : ℝ} {m : ℂ}
      (_ : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k →
    0 < Bs → ∀ r i : ℕ, k r ≤ i → i < k (r + 1) → gridTime g i ≤ 60 * Real.log 𝔪 →
      stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i → 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242 →
      242 * CP ^ 2 ≤ capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) → ∀ x : Site l,
      (genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
          (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ))
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0))
          (gridX g (1 / 𝔪) i ω, gridTime g i) x x).re /
          capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) ≤
        -(115 / 121) * (wNorm 4 (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass
            (Stage.colY (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) x) ^ 4 /
            capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i)) +
          363 * CP ^ 2 / capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) +
          rowBarrier_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) := by
  unfold rowBarrier_K₂
  rw [dite_eq_left_of_eq_true (eq_true hB₀)]
  exact (rowBarrier_nodeDrift B₀ hB₀).choose_spec

/-- The normalized column moment `X_x(i) = ‖Y_x‖⁴_{4,c}/B(s_i)` of (14.2) [wa:ordinary] along the
run of stage `r`. -/
def rowBarrier_X {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (E 𝔪 𝔟 ρ Bs : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i : ℕ) (x : Site l) : ℝ :=
  wNorm 4 (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass
      (Stage.colY (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) x) ^ 4 /
    capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i)

/-- The arithmetic of one node: with `Y = w₁/B₀ = X + τD + P + e`, `D ≤ c₁ − (115/121)X`,
`P + e ≤ s`, `0 ≤ X ≤ 1` and `B₀ ≤ e^{τ/4}B₁`,
`w₁/B₁ ≤ X + τ(c₁ + τ/16 + (τc₁ + s)/2 − (7/10)X) + P + e`. -/
private theorem rowBarrier_arith {X τ D P e c₁ s B0 B1 w1 : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 100)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hw1 : 0 ≤ w1) (hB0 : 0 < B0) (hB1 : 0 < B1)
    (hB : B0 ≤ Real.exp (τ / 4) * B1) (heq : w1 / B0 = X + τ * D + P + e)
    (hD : D ≤ c₁ - 115 / 121 * X) (hc₁ : 0 ≤ c₁) (hPe : P + e ≤ s) (hs0 : 0 ≤ s) :
    w1 / B1 ≤ X + τ * (c₁ + τ / 16 + (τ * c₁ + s) / 2 - 7 / 10 * X) + P + e := by
  have hY0 : 0 ≤ w1 / B0 := div_nonneg hw1 hB0.le
  have hexp : Real.exp (τ / 4) ≤ 1 + τ / 4 + (τ / 4) ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := τ / 4) (by rw [abs_le]; constructor <;> linarith)
    linarith [(abs_le.1 h).2]
  have h1 : w1 / B1 ≤ w1 / B0 * Real.exp (τ / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hB0, div_mul_eq_mul_div, div_le_iff₀ hB1]
    calc w1 * B0 ≤ w1 * (Real.exp (τ / 4) * B1) := mul_le_mul_of_nonneg_left hB hw1
      _ = w1 * Real.exp (τ / 4) * B1 := by ring
  have hY : w1 / B0 ≤ X + τ * c₁ + s := by
    have : τ * D ≤ τ * c₁ := by
      have := mul_le_mul_of_nonneg_left hD hτ0
      nlinarith
    linarith
  have h2 : w1 / B0 * Real.exp (τ / 4) ≤ w1 / B0 * (1 + τ / 4 + (τ / 4) ^ 2) :=
    mul_le_mul_of_nonneg_left hexp hY0
  have h3 : w1 / B0 * (τ / 4 + (τ / 4) ^ 2) ≤ (X + τ * c₁ + s) * (τ / 4 + (τ / 4) ^ 2) :=
    mul_le_mul_of_nonneg_right hY (by positivity)
  have h4 : X * (τ / 4 + (τ / 4) ^ 2) ≤ τ / 4 * X + τ * (τ / 16) := by
    have : X * (τ / 4) ^ 2 ≤ 1 * (τ / 4) ^ 2 := mul_le_mul_of_nonneg_right hX1 (sq_nonneg _)
    nlinarith
  have hs : 0 ≤ τ * c₁ + s := by positivity
  have h5 : (τ * c₁ + s) * (τ / 4 + (τ / 4) ^ 2) ≤ τ * ((τ * c₁ + s) / 2) := by
    have : τ / 4 + (τ / 4) ^ 2 ≤ τ / 2 := by nlinarith
    nlinarith
  have h6 : τ * D ≤ τ * (c₁ - 115 / 121 * X) := mul_le_mul_of_nonneg_left hD hτ0
  have h7 : τ * (c₁ - 115 / 121 * X) + τ / 4 * X ≤ τ * (c₁ - 7 / 10 * X) := by nlinarith
  nlinarith


/-! ### The barrier of the column moment along a stage -/

/-- The discrete barrier of the column moment `X = ‖Y_x‖⁴_{4,c}/B` of (14.2) [wa:ordinary]
along the nodes `i₀ ≤ i ≤ K` of a stage: if every window `s ≤ e` satisfies
`X_e ≤ X_s + ∑_{s ≤ i < e} τ_i(c − aX_i) + η` with `a > 0`, `X ≥ 0`, `τ ≥ 0` and
`τ_i c ≤ δ` with `δ ≥ 0`, then `X_e ≤ max(X_{i₀}, c/a) + δ + η` at every node. -/
private theorem rowBarrier_barrier {i₀ K : ℕ} {X τ : ℕ → ℝ} {a c δ η : ℝ} (ha : 0 < a)
    (hX : ∀ i, 0 ≤ X i) (hτ : ∀ i, 0 ≤ τ i) (hδ0 : 0 ≤ δ)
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
      have := mul_nonneg (hτ s) (mul_nonneg ha.le (hX s))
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

/-! ### The barrier along a stage -/

section Stage

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

/-- The barrier of the column moment along the run of stage `r` (§14.1): on the nodes
`k_r ≤ e' ≤ e` before the stop where the ordinary condition holds,
`X_x(e') ≤ max(X_x(k_r), 2/7) + τ_max/5 + 𝔟^{−d/200} + (l²)^{−4} + (l²)^{−3}·60 log 𝔪/B_*`. -/
theorem rowBarrier_stage {J : ℕ}
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs (rowNode_C₁ J) (rowNode_A₁ J) jstar m g ℰ k
      ω N j)
    (hBs : 0 < Bs) (h2976 : 2976 * CP ^ 2 ≤ Bs) (h242 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242)
    (hcap : ∀ s t, dExp * Real.log 𝔟 ≤ s → s ≤ t →
      capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) s ≤
        Real.exp ((t - s) / 4) * capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) t)
    {τm : ℝ} (hτm0 : 0 ≤ τm) (hτm : τm ≤ 1 / 100)
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm)
    (hsm : rowBarrier_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) +
      𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) / Bs ≤
        1 / 100)
    (r e : ℕ) (hr : r ≤ j) (hre : k r ≤ e) (her : e ≤ k (r + 1)) (hen : e ≤ n)
    (heb : e - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r)
    (ht : ∀ i ≤ e, gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : ∀ i, k r ≤ i → i < e → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) (x : Site l)
    (e' : ℕ) (he'1 : k r ≤ e') (he'2 : e' ≤ e) :
    rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω r e' x ≤
      max (rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω r (k r) x) (2 / 7) + τm / 5 +
        (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
          ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs) := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hK0 : 0 < 𝔪 / m.im := div_pos h𝔪0 hY
  obtain ⟨hK₂, hdrift⟩ := rowBarrier_K₂_spec h.hB₀
  set K₂ := rowBarrier_K₂ B₀ with hK₂def
  set X : ℕ → ℝ := fun i => rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω r i x with hXdef
  set τ : ℕ → ℝ := fun i => gridTime g (i + 1) - gridTime g i with hτdef
  set Bf : ℕ → ℝ := fun i => capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) with hBf
  set tol := 𝔟 ^ (-(dExp / 200)) with htol
  set tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) with htolχ
  set ε₀ := ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) with hε₀
  have hε₀0 : 0 ≤ ε₀ := Real.rpow_nonneg (by positivity) _
  have htol0 : 0 ≤ tol := Real.rpow_nonneg h𝔟0.le _
  have htolχ0 : 0 ≤ tolχ := Real.rpow_nonneg (by positivity) _
  have hK₂t : 0 ≤ K₂ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) :=
    mul_nonneg (mul_nonneg hK₂.le (sq_nonneg _)) (Real.rpow_nonneg h𝔟0.le _)
  have hε₀B : 0 ≤ ε₀ / Bs := div_nonneg hε₀0 hBs.le
  have hBfs : ∀ i, Bs ≤ Bf i := fun i => rowBarrier_capB_ge hK0 h𝔟0
  have hBf0 : ∀ i, 0 < Bf i := fun i => hBs.trans_le (hBfs i)
  have hτ0 : ∀ i, 0 ≤ τ i := fun i => sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hs0 : ∀ i, k 0 ≤ i → dExp * Real.log 𝔟 ≤ gridTime g i := fun i hi =>
    H.s0 ▸ stb_time_mono g hi
  have heb' : e ≤ k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r := by omega
  obtain ⟨hdrawT, hprimT, hchaosT⟩ := H.tests r hr
  have hmem := rowBarrier_obs_mem (l := l) 𝔪 Bs 𝔟 m jstar
  have hX0 : ∀ i, 0 ≤ X i := fun i => div_nonneg (by positivity) (hBf0 i).le
  set Pn : ℕ → ℝ := fun i => (gridPrimitive g (1 / 𝔪)
    (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (rowBarrier_obs 𝔪 Bs 𝔟 m)) ω i (i + 1) x x).re with hPn
  set Hn : ℕ → ℂ := fun i => ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
    ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
        (rowBarrier_obs 𝔪 Bs 𝔟 m) i) (gridX g (1 / 𝔪) i ω) x x *ᵥ
        fun y => ((drawAt ω i y : ℝ) : ℂ)) -
      (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (rowBarrier_obs 𝔪 Bs 𝔟 m) i)
        (gridX g (1 / 𝔪) i ω) x x).trace) with hHn
  -- one node
  have hnode : ∀ i, k r ≤ i → i < e →
      X (i + 1) ≤ X i + τ i * (1 / 5 - 7 / 10 * X i) + Pn i + (Hn i).re + ε₀ * τ i / Bs := by
    intro i hri hie
    have hir : i < k (r + 1) := lt_of_lt_of_le hie her
    have hin : i < n := lt_of_lt_of_le hie hen
    have hti := ht i hie.le
    have hordi := hord i hri hie
    have hdi := hdrawT i hri (lt_of_lt_of_le hie heb') hin
    have hEq := rowBarrier_nodeEq H hBs r i hri hir hin hti hordi hdi x
    have hD := hdrift l h g ℰ k ω H.symm H.mono hBs r i hri hir hti hordi h242
      (by have := hBfs i; nlinarith [sq_nonneg CP]) x
    have hk0i : k 0 ≤ i := (H.mono.monotone (Nat.zero_le r)).trans hri
    have hratio : Bf i ≤ Real.exp (τ i / 4) * Bf (i + 1) :=
      hcap _ _ (hs0 i hk0i) (stb_time_mono g (Nat.le_succ i))
    -- `X_i ≤ 1`
    have hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome := by
      rw [stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k H.mono ω r i hri hir]
      exact hordi.1
    have hRS := rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω H.symm H.mono h𝔪0 hY h.h𝔟 r i hri hir.le hsome
    have hO : scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i)
        (gridTime g i) := by
      rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k H.mono ω r i hri hir]
      exact hordi.2
    have hJB := hO.2.2.2.2.2.1
    have hw0J : wNorm 4 (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass
        (Stage.colY (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) x) ^ 4 ≤
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).J 0 := by
      rw [rowBarrier_w4_D _ hRS x]
      have := le_ciSup (f := fun a => ∑ b, (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass b *
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).rho a b ^ (2 * 0) *
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).D a b ^ 2) (Set.finite_range _).bddAbove x
      simpa only [RespData.J, mul_zero, pow_zero, mul_one] using this
    have hX1 : X i ≤ 1 := by
      change _ / Bf i ≤ 1
      rw [div_le_one (hBf0 i)]
      exact hw0J.trans hJB
    -- single nodes
    have hib : i + 1 ≤ k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r := by omega
    have hP1 : |Pn i| ≤ tol :=
      (Complex.abs_re_le_norm _).trans ((rowNode_entry_le_opNorm _ x x).trans
        (hprimT _ hmem i (i + 1) hri (Nat.le_succ i) hib))
    have hH1 : |(Hn i).re| ≤ tolχ := by
      have h1 := hchaosT _ hmem i (i + 1) hri (Nat.le_succ i) hib x x
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
      exact (Complex.abs_re_le_norm _).trans h1
    set G := (genM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (r + 1)) E (1 / 𝔪) m.im ρ
          (fun d => diagonal fun x => ((wNorm 4 d.mass (Stage.colY d x) ^ 4 : ℝ) : ℂ))
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0))
          (gridX g (1 / 𝔪) i ω, gridTime g i) x x).re with hG
    set w1 := wNorm 4 (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)).mass
          (Stage.colY (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (i + 1)) x) ^ 4 with hw1
    set w0 := wNorm 4 (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i).mass
          (Stage.colY (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) x) ^ 4 with hw0
    set c₁ := 363 * CP ^ 2 / Bf i + K₂ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) with hc₁
    set er := w1 / Bf i - w0 / Bf i - τ i * (G / Bf i) - Pn i - (Hn i).re with her'
    have hXi : X i = w0 / Bf i := rfl
    have hXi1 : X (i + 1) = w1 / Bf (i + 1) := rfl
    have her1 : |er| ≤ ε₀ * τ i / Bf i := hEq
    have h363 : 363 * CP ^ 2 / Bf i ≤ 1 / 8 := by
      rw [div_le_iff₀ (hBf0 i)]
      have := hBfs i
      nlinarith [sq_nonneg CP]
    have hc₁0 : 0 ≤ c₁ := add_nonneg (div_nonneg (by positivity) (hBf0 i).le) hK₂t
    have hτi1 : τ i ≤ 1 / 100 := (hτ i hin).trans hτm
    have hετ : ε₀ * τ i / Bf i ≤ ε₀ / Bs := by
      rw [div_le_div_iff₀ (hBf0 i) hBs]
      have h1 : ε₀ * τ i * Bs ≤ ε₀ * 1 * Bs := by
        have := mul_le_mul_of_nonneg_left (hτi1.trans (by norm_num : (1 / 100 : ℝ) ≤ 1)) hε₀0
        exact mul_le_mul_of_nonneg_right this hBs.le
      have h2 : ε₀ * 1 * Bs ≤ ε₀ * Bf i := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (hBfs i) hε₀0
      linarith
    have hA := rowBarrier_arith (X := w0 / Bf i) (τ := τ i) (D := G / Bf i)
      (P := Pn i + (Hn i).re) (e := er) (c₁ := c₁) (s := tol + tolχ + ε₀ / Bs)
      (B0 := Bf i) (B1 := Bf (i + 1)) (w1 := w1) (hτ0 i) hτi1 (hX0 i) hX1 (by positivity)
      (hBf0 i) (hBf0 (i + 1)) hratio (by rw [her']; ring) (by rw [hc₁]; linarith) hc₁0
      (by linarith [(abs_le.1 hP1).2, (abs_le.1 hH1).2, (abs_le.1 her1).2])
      (by positivity)
    have hctot : c₁ + τ i / 16 + (τ i * c₁ + (tol + tolχ + ε₀ / Bs)) / 2 ≤ 1 / 5 := by
      have hc₁1 : c₁ ≤ 1 / 8 + 1 / 100 := by rw [hc₁]; linarith
      have : τ i * c₁ ≤ 1 / 100 * (1 / 8 + 1 / 100) :=
        mul_le_mul hτi1 hc₁1 hc₁0 (by norm_num)
      have := hτ0 i
      linarith
    have h1 := mul_le_mul_of_nonneg_left (by linarith : c₁ + τ i / 16 +
      (τ i * c₁ + (tol + tolχ + ε₀ / Bs)) / 2 - 7 / 10 * (w0 / Bf i) ≤
        1 / 5 - 7 / 10 * (w0 / Bf i)) (hτ0 i)
    have h2 : er ≤ ε₀ * τ i / Bs := by
      have := (abs_le.1 her1).2
      have h3 : ε₀ * τ i / Bf i ≤ ε₀ * τ i / Bs :=
        div_le_div_of_nonneg_left (mul_nonneg hε₀0 (hτ0 i)) hBs (hBfs i)
      linarith
    rw [hXi1, hXi]
    linarith
  -- windows
  have hwin0 : ∀ s', k r ≤ s' → ∀ e', s' ≤ e' → e' ≤ e →
      X e' ≤ X s' + (∑ i ∈ Finset.Ico s' e', τ i * (1 / 5 - 7 / 10 * X i)) +
        (gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r (rowBarrier_obs 𝔪 Bs 𝔟 m))
          ω s' e' x x).re + (∑ i ∈ Finset.Ico s' e', Hn i).re +
        ε₀ * (gridTime g e' - gridTime g s') / Bs := by
    intro s' hs' e' hse'
    induction e', hse' using Nat.le_induction with
    | base =>
      intro _
      simp [gridPrimitive]
    | succ e' hse' ih =>
      intro he
      have h1 := ih (by omega)
      have h2 := hnode e' (hs'.trans hse') (by omega)
      have hP : gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
          (rowBarrier_obs 𝔪 Bs 𝔟 m)) ω s' (e' + 1) =
          gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
            (rowBarrier_obs 𝔪 Bs 𝔟 m)) ω s' e' +
          gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
            (rowBarrier_obs 𝔪 Bs 𝔟 m)) ω e' (e' + 1) := by
        simp only [gridPrimitive]
        rw [Finset.sum_Ico_succ_top hse', Nat.Ico_succ_singleton, Finset.sum_singleton]
      rw [Finset.sum_Ico_succ_top hse', Finset.sum_Ico_succ_top hse', hP, Matrix.add_apply,
        Complex.add_re, Complex.add_re]
      have e1 : ε₀ * (gridTime g (e' + 1) - gridTime g s') / Bs =
          ε₀ * (gridTime g e' - gridTime g s') / Bs + ε₀ * τ e' / Bs := by
        simp only [hτdef]
        ring
      rw [e1]
      have : Pn e' = (gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
          (rowBarrier_obs 𝔪 Bs 𝔟 m)) ω e' (e' + 1) x x).re := rfl
      linarith
  have hwin : ∀ s' e'', k r ≤ s' → s' ≤ e'' → e'' ≤ e →
      X e'' ≤ X s' + (∑ i ∈ Finset.Ico s' e'', τ i * (1 / 5 - 7 / 10 * X i)) +
        (tol + tolχ + ε₀ * (60 * Real.log 𝔪) / Bs) := by
    intro s' e'' hs' hse he
    have h1 := hwin0 s' hs' e'' hse he
    have hb : e'' ≤ k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r := he.trans heb'
    have h2 : (gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω r
        (rowBarrier_obs 𝔪 Bs 𝔟 m)) ω s' e'' x x).re ≤ tol :=
      (Complex.re_le_norm _).trans ((rowNode_entry_le_opNorm _ x x).trans
        (hprimT _ hmem s' e'' hs' hse hb))
    have h3 : (∑ i ∈ Finset.Ico s' e'', Hn i).re ≤ tolχ :=
      (Complex.re_le_norm _).trans (hchaosT _ hmem s' e'' hs' hse hb x x)
    have h4 : ε₀ * (gridTime g e'' - gridTime g s') / Bs ≤ ε₀ * (60 * Real.log 𝔪) / Bs := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε₀0) hBs.le
      have := stb_time_nonneg g s'
      linarith [ht e'' he]
    linarith
  have hB := rowBarrier_barrier (i₀ := k r) (K := e) (X := X) (τ := τ) (a := 7 / 10) (c := 1 / 5)
    (δ := τm / 5) (η := tol + tolχ + ε₀ * (60 * Real.log 𝔪) / Bs) (by norm_num) hX0 hτ0
    (by linarith) ?_ hwin e' he'1 he'2
  · rw [show (1 / 5 : ℝ) / (7 / 10) = 2 / 7 by norm_num] at hB
    exact hB
  · intro i hi1 hi2
    have := hτ i (by omega)
    linarith

end Stage


/-! ### The jumps at the joins -/

/-- `(u⁴ − α⁴) ≤ 4(T + η)(1 + T + η)³` for `u = (1 + T)α + η` and `0 ≤ α ≤ 1`. -/
private theorem rowBarrier_pow4 {α T η : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    (hη : 0 ≤ η) :
    ((1 + T) * α + η) ^ 4 ≤ α ^ 4 + 4 * (T + η) * (1 + T + η) ^ 3 := by
  set u := (1 + T) * α + η with hu
  have hua : α ≤ u := by nlinarith
  have hu1 : u ≤ 1 + T + η := by nlinarith
  have hu0 : 0 ≤ u := by positivity
  have hd : u - α ≤ T + η := by nlinarith
  have e : u ^ 4 - α ^ 4 = (u - α) * (u ^ 3 + u ^ 2 * α + u * α ^ 2 + α ^ 3) := by ring
  have hs : u ^ 3 + u ^ 2 * α + u * α ^ 2 + α ^ 3 ≤ 4 * (1 + T + η) ^ 3 := by
    have h1 : u ^ 2 * α ≤ u ^ 3 := by
      have := mul_le_mul_of_nonneg_left hua (sq_nonneg u)
      nlinarith
    have h2 : u * α ^ 2 ≤ u ^ 3 := by
      have := mul_le_mul hua hua hα0 hu0
      nlinarith
    have h3 : α ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hα0 hua 3
    have h4 : u ^ 3 ≤ (1 + T + η) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
    linarith
  have hs0 : 0 ≤ u ^ 3 + u ^ 2 * α + u * α ^ 2 + α ^ 3 := by positivity
  have h5 : (u - α) * (u ^ 3 + u ^ 2 * α + u * α ^ 2 + α ^ 3) ≤ (T + η) * (4 * (1 + T + η) ^ 3) :=
    mul_le_mul hd hs hs0 (by positivity)
  linarith

/-- The column moment across a jump (Proposition 9 [co:jump] and the join line of §14.1): if the
jump keeps `𝔪`, `β`, moves the field by `|ν⁺ − ν| ≤ |y|T` with `T ≤ 1/2`, and the column moves by
`‖Y⁺_x − Y_x‖_{4,c⁺} ≤ q` with `q⁴ ≤ η⁴B`, then
`‖Y⁺_x‖⁴_{4,c⁺}/B ≤ ‖Y_x‖⁴_{4,c}/B + 4(T + η)(1 + T + η)³` whenever `‖Y_x‖⁴_{4,c} ≤ B`. -/
private theorem rowBarrier_join_data (d d' : RespData l) (hc : ∀ a, 0 < d.mass a)
    (hc' : ∀ a, 0 < d'.mass a) (hm : d'.m = d.m) (hβ : d'.β = d.β) {T η B q : ℝ}
    (hT0 : 0 ≤ T) (hT : T ≤ 1 / 2) (hη0 : 0 ≤ η) (hB : 0 < B)
    (hν : ∀ a, ‖d'.ν a - d.ν a‖ ≤ |d.y a| * T) (x : Site l)
    (hcol : wNorm 4 d'.mass (Stage.colY d' x - Stage.colY d x) ≤ q) (hq : q ^ 4 ≤ η ^ 4 * B)
    (hX : wNorm 4 d.mass (Stage.colY d x) ^ 4 ≤ B) :
    wNorm 4 d'.mass (Stage.colY d' x) ^ 4 / B ≤
      wNorm 4 d.mass (Stage.colY d x) ^ 4 / B + 4 * (T + η) * (1 + T + η) ^ 3 := by
  set a := wNorm 4 d.mass (Stage.colY d x) with ha
  have ha0 : 0 ≤ a := rowBarrier_wNorm_nonneg 4 hc _
  -- the masses move by at most the factor `(1 − T)²`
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
  have h1 : wNorm 4 d'.mass (Stage.colY d x) ≤ (1 + T) * a := by
    refine rowBarrier_wNorm_cmp (by norm_num) (by linarith) (fun z => ?_) hc hc'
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
  have h2 : wNorm 4 d'.mass (Stage.colY d' x) ≤ (1 + T) * a + q := by
    have e : Stage.colY d' x = Stage.colY d x + (Stage.colY d' x - Stage.colY d x) := by abel
    rw [e]
    refine (rowBarrier_wNorm_add (by norm_num) hc' _ _).trans ?_
    linarith
  set b := B ^ (1 / 4 : ℝ) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hB _
  have hb4 : b ^ 4 = B := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hB.le]
    norm_num
  have hq0 : 0 ≤ q := (rowBarrier_wNorm_nonneg 4 hc' _).trans hcol
  have hqb : q ≤ η * b := by
    refine (pow_le_pow_iff_left₀ hq0 (mul_nonneg hη0 hb0.le) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, hb4]
    exact hq
  have hab : a ≤ b := by
    refine (pow_le_pow_iff_left₀ ha0 hb0.le (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [hb4]
    exact hX
  set α := a / b with hα
  have hα0 : 0 ≤ α := div_nonneg ha0 hb0.le
  have hα1 : α ≤ 1 := (div_le_one hb0).2 hab
  have hw0 := rowBarrier_wNorm_nonneg 4 hc' (Stage.colY d' x)
  have h3 : wNorm 4 d'.mass (Stage.colY d' x) / b ≤ (1 + T) * α + η := by
    rw [div_le_iff₀ hb0, add_mul, mul_assoc, hα, div_mul_cancel₀ _ hb0.ne']
    linarith
  have h4 := rowBarrier_pow4 hα0 hα1 hT0 hη0
  have h5 : (wNorm 4 d'.mass (Stage.colY d' x) / b) ^ 4 ≤ ((1 + T) * α + η) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg hw0 hb0.le) h3 4
  have e1 : wNorm 4 d'.mass (Stage.colY d' x) ^ 4 / B =
      (wNorm 4 d'.mass (Stage.colY d' x) / b) ^ 4 := by rw [div_pow, hb4]
  have e2 : a ^ 4 / B = α ^ 4 := by rw [hα, div_pow, hb4]
  rw [e1, e2]
  linarith



/-! ### The column moment along the prefix of the `ℰ`-process -/

section Path

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {jstar : ℕ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {N j : ℕ}

/-- The state just before a join with a root is a positive solution. -/
theorem rowBarrier_preRS (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪)
    (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r : ℕ)
    (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome) :
    RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hrs := stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω
  have hP : stagePreRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r = stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r := by
    rw [stagePreRoot_eq_E, hE]
  have h1 := hrs.1 r (by rw [hP]; exact hroot)
  rwa [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω r] at h1

/-- The column moment across the jump at join `r` (Proposition 9 [co:jump] and the join line of
§14.1): `X_x(k_r) ≤ ‖Y_x‖⁴_{4,c}(Pre_r)/B + 4(t_* + η)(1 + t_* + η)³` when the column moves by
`‖Y⁺_x − Y_x‖⁴_{4,c⁺} ≤ η⁴B` and `‖Y_x‖⁴_{4,c}(Pre_r) ≤ B`, `B = B(s_{k_r})`. -/
theorem rowBarrier_join {J : ℕ}
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs (rowNode_C₁ J) (rowNode_A₁ J) jstar m g ℰ k
      ω N j)
    (hBs : 0 < Bs) (r : ℕ) (hr : r ≤ j + 1)
    (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome) (hT0 : 0 ≤ tStar 𝔟)
    (hT : tStar 𝔟 ≤ 1 / 2) {η : ℝ} (hη0 : 0 ≤ η) (x : Site l)
    (hcol : wNorm 4 (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).mass
        (Stage.colY (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) x -
          Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤
      η ^ 4 * capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k r)))
    (hX : wNorm 4 (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).mass
        (Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤
      capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k r))) :
    rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω r (k r) x ≤
      wNorm 4 (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).mass
          (Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) x) ^ 4 /
        capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k r)) +
      4 * (tStar 𝔟 + η) * (1 + tStar 𝔟 + η) ^ 3 := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hkr : k r < k (r + 1) := H.mono (Nat.lt_succ_self r)
  have hpost := rowNode_post E 𝔪 𝔟 ρ m g ℰ k ω r hroot (H.jump r hr)
  set d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r with hd
  set d' := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r) with hd'
  have hd'D : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r) = d' :=
    (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k H.mono ω r (k r) le_rfl hkr).symm
  have hRS' : RootState d' := rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω H.symm H.mono h𝔪0 hY h.h𝔟 r
    (k r) le_rfl hkr.le (by rw [hpost]; rfl)
  have hRS : RootState d := rowBarrier_preRS H.symm H.mono h𝔪0 hY h.h𝔟 r hroot
  have hc := (field_markov d hRS).2.2.2.2.1
  have hc' := (field_markov d' hRS').2.2.2.2.1
  have hB : 0 < capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k r)) :=
    hBs.trans_le (rowBarrier_capB_ge (div_pos h𝔪0 hY) h𝔟0)
  have hν : ∀ a, ‖d'.ν a - d.ν a‖ ≤ |d.y a| * tStar 𝔟 := by
    intro a
    have hY' : (m.im : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    have e : d'.ν a = (jumpState d (ℰ r ω) (tStar 𝔟)).ν a := by
      change ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).getD 0) a / (m.im : ℂ) = _
      rw [hpost, Option.getD_some]
      field_simp
    rw [e]
    exact rowNode_jump_nu d (ℰ r ω) (H.jump r hr) a
  rw [hd'D] at hcol
  have hm1 : d'.m = d.m := Eq.trans (b := 1 / (1 / 𝔪 * m.im)) rfl rfl
  have hβ1 : d'.β = d.β :=
    Eq.trans (b := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r))) rfl rfl
  have H1 := rowBarrier_join_data d d' hc hc' hm1 hβ1 hT0 hT hη0 hB hν x le_rfl hcol hX
  exact H1

/-- The column moment along the prefix up to the node `i'` of stage `s` (§14.1): with the
start `‖Y_x‖⁴_{4,c} ≤ B/8` at the first join, the jumps of the joins and the barrier along every
stage, `X_x(i') < 1` on the run of stage `s`. -/
theorem rowBarrier_path {J : ℕ}
    (H : rowNode_Run l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs (rowNode_C₁ J) (rowNode_A₁ J) jstar m g ℰ k
      ω N j)
    (hBs : 0 < Bs) (h2976 : 2976 * CP ^ 2 ≤ Bs) (h242 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 242)
    (hcap : ∀ s t, dExp * Real.log 𝔟 ≤ s → s ≤ t →
      capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) s ≤
        Real.exp ((t - s) / 4) * capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) t)
    {τm : ℝ} (hτm0 : 0 ≤ τm) (hτm : τm ≤ 1 / 100)
    (hτ : ∀ i < n, gridTime g (i + 1) - gridTime g i ≤ τm)
    (hsm : rowBarrier_K₂ B₀ * (1 + Real.log 𝔪) ^ 2 * 𝔟 ^ (-(dExp / 36)) +
      𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) + ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) / Bs ≤
        1 / 100)
    (hT0 : 0 ≤ tStar 𝔟) (hT : tStar 𝔟 ≤ 1 / 2) {η : ℝ} (hη0 : 0 ≤ η)
    (hJoin : ∀ r ≤ j + 1, ∀ x, wNorm 4 (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).mass
        (Stage.colY (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) x -
          Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) x) ^ 4 ≤
      η ^ 4 * capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k r)))
    (hstart : ∀ x, wNorm 4 (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).mass
        (Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) x) ^ 4 ≤
      1 / 8 * capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k 0)))
    (hglob : ((N : ℝ) + 1) * (τm / 5 + (𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
      ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs) +
        4 * (tStar 𝔟 + η) * (1 + tStar 𝔟 + η) ^ 3) ≤ 1 / 2)
    (s i' : ℕ) (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1))
    (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i))
    (x : Site l) :
    rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω s i' x < 1 := by
  have h := H.env
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have h𝔟0 : 0 < 𝔟 := by linarith [h.h𝔟]
  have hK0 : 0 < 𝔪 / m.im := div_pos h𝔪0 hY
  obtain ⟨hin', htime, hruns⟩ := rowNode_runPath H s i' hsj hlo hhi hlast hOrd
  set σ := 𝔟 ^ (-(dExp / 200)) + ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) +
    ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs with hσ
  set jinc := 4 * (tStar 𝔟 + η) * (1 + tStar 𝔟 + η) ^ 3 with hjinc
  set inc := τm / 5 + σ + jinc with hinc
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith [h.h𝔪])
  have hσ0 : 0 ≤ σ := by
    have h1 : 0 ≤ 𝔟 ^ (-(dExp / 200)) := Real.rpow_nonneg h𝔟0.le _
    have h2 : 0 ≤ ((l : ℝ) ^ 2) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h3 : 0 ≤ ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) * (60 * Real.log 𝔪) / Bs :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)) hBs.le
    linarith
  have hjinc0 : 0 ≤ jinc := by positivity
  have hinc0 : 0 ≤ inc := by positivity
  have hsN : (s : ℝ) + 1 ≤ N + 1 := by
    have : s ≤ N := hsj.trans H.jN
    exact_mod_cast Nat.add_le_add_right this 1
  have hsmall : ((s : ℝ) + 1) * inc ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hsN hinc0).trans hglob
  have hB : ∀ i, 0 < capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i) := fun i =>
    hBs.trans_le (rowBarrier_capB_ge hK0 h𝔟0)
  -- the stage barrier at a node of a stage `r ≤ s`, `r ≤ j`
  have hstage : ∀ r ≤ s, r ≤ j → ∀ e', k r ≤ e' → e' ≤ min (k (r + 1)) i' →
      rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω r e' x ≤
        max (rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω r (k r) x) (2 / 7) + τm / 5 + σ := by
    intro r hrs hrj e' he1 he2
    obtain ⟨-, hord, hstop⟩ := hruns r hrs
    have hkr : k r ≤ i' := (H.mono.monotone hrs).trans hlo
    exact rowBarrier_stage H hBs h2976 h242 hcap hτm0 hτm hτ hsm r (min (k (r + 1)) i') hrj
      (le_min (H.mono.monotone (Nat.le_succ r)) hkr) (min_le_left _ _)
      ((min_le_right _ _).trans hin') hstop (fun i hi => htime i (hi.trans (min_le_right _ _)))
      hord x e' he1 he2
  -- the starts of the stages
  have hU : ∀ r ≤ s, rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω r (k r) x ≤ 2 / 7 + jinc + r * inc := by
    intro r
    induction r with
    | zero =>
      intro _
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome := H.root0
      have hs0 := hstart x
      have h1 := rowBarrier_join H hBs 0 (Nat.zero_le _) hroot hT0 hT hη0 x
        (hJoin 0 (Nat.zero_le _) x) (hs0.trans (by linarith [hB (k 0)]))
      have h2 : wNorm 4 (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).mass
          (Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) x) ^ 4 /
          capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k 0)) ≤ 1 / 8 := by
        rw [div_le_iff₀ (hB (k 0))]
        exact hs0
      push_cast
      linarith
    | succ r ih =>
      intro hr1
      have hrs : r ≤ s := by omega
      have hrj : r ≤ j := by omega
      have hk1 : k (r + 1) ≤ i' := (H.mono.monotone hr1).trans hlo
      have hmin : min (k (r + 1)) i' = k (r + 1) := min_eq_left hk1
      have hb := hstage r hrs hrj (k (r + 1)) (H.mono.monotone (Nat.le_succ r)) (by rw [hmin])
      have hU1 := ih hrs
      have hpre : rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω r (k (r + 1)) x ≤
          2 / 7 + jinc + r * inc + τm / 5 + σ := by
        have : max (rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω r (k r) x) (2 / 7) ≤
            2 / 7 + jinc + r * inc :=
          max_le hU1 (by have := mul_nonneg (Nat.cast_nonneg r) hinc0; linarith)
        linarith
      have hpre' : wNorm 4 (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).mass
          (Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) x) ^ 4 /
          capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k (r + 1))) =
          rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω r (k (r + 1)) x := by
        rw [rowBarrier_X, stageRunDataE_eq_pre]
      have hrinc : ((r : ℝ) + 1) * inc ≤ 1 / 2 := by
        have : (r : ℝ) + 1 ≤ s + 1 := by exact_mod_cast Nat.add_le_add_right hrs 1
        exact (mul_le_mul_of_nonneg_right (by linarith) hinc0).trans hsmall
      have hX1 : wNorm 4 (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).mass
          (Stage.colY (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)) x) ^ 4 ≤
          capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g (k (r + 1))) := by
        rw [← div_le_one (hB _), hpre']
        nlinarith
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact (hruns r hrs).1 _ (H.mono.monotone (Nat.le_succ r)) (by rw [hmin])
      have hj := rowBarrier_join H hBs (r + 1) (by omega) hroot hT0 hT hη0 x
        (hJoin (r + 1) (by omega) x) hX1
      rw [hpre'] at hj
      push_cast
      nlinarith
  have hUs := hU s le_rfl
  rcases Nat.lt_or_ge j s with hjs | hsj'
  · have hs' : s = j + 1 := by omega
    rw [hlast hs']
    have : (s : ℝ) * inc + jinc ≤ ((s : ℝ) + 1) * inc := by nlinarith
    linarith
  · have hb := hstage s le_rfl hsj' i' hlo (le_min hhi le_rfl)
    have : max (rowBarrier_X E 𝔪 𝔟 ρ Bs m g ℰ k ω s (k s) x) (2 / 7) ≤ 2 / 7 + jinc + s * inc :=
      max_le hUs (by have := mul_nonneg (Nat.cast_nonneg s) hinc0; linarith)
    nlinarith

end Path

/-- `J₀ ≤ B` of (14.2) [wa:ordinary] from the column moments: if every row sum
`∑_b c_b D_{ab}²` is at most `B`, then `J₀ ≤ B`. -/
theorem rowBarrier_J_le (d : RespData l) {B : ℝ}
    (h : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ B) : d.J 0 ≤ B := by
  unfold RespData.J
  refine ciSup_le fun a => ?_
  simpa only [mul_zero, pow_zero, mul_one] using h a

end Anderson2D.Stage
