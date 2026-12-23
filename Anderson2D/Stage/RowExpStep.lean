module

public import Anderson2D.Stage.RowExpCaps
public import Anderson2D.Stage.PassDiagPath

/-!
# One step of the row functionals along the path

For the row tests of §14.5, (14.11) [wa:high], (14.12) [wa:decline], (14.13) [wa:shells], of
Proposition 8 [wa:prop]: the second-order expansion of a real function of the state over one step
of the grid, the sizes and the branch at a node of a stage, and the size of the remainder on a fine
grid.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-! ### The expansion of a real function of the state -/

omit [NeZero l] Ωs in
/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem rs_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

omit [NeZero l] in
/-- The step variance `β_s − β_{s'}` against `β_sΔs`, `β_s = γe^{−s}`. -/
private theorem rs_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := rs_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem rs_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
    D c c = ∑ y, ∑ y', (c y : ℂ) * (c y' : ℂ) * D (Pi.single y 1) (Pi.single y' 1) := by
  have hc : c = ∑ y, c y • (Pi.single y 1 : Site l → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun y _ => ?_
    ext x
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

omit Ωs in
/-- The complexification of a real function with a cap has the same cap. -/
theorem rowExpStep_ofReal {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    {f : (Site l → ℝ) × ℝ → ℝ} {K : ℝ} (h : branchStep_cap W f K) :
    branchStep_cap W (fun q => ((f q : ℝ) : ℂ)) K := by
  obtain ⟨hT, hfc, hfb⟩ := h
  refine ⟨hT, Complex.ofRealCLM.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hW.mem_nhds hq)
  have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hca
    (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ 3)
  have h2 : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul]
  exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) h2).trans (hfb q hq j hj))

omit Ωs in
/-- The first-order bound of a function with a cap on a convex set. -/
theorem rowExpStep_first {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W) (hWc : Convex ℝ W)
    {f : (Site l → ℝ) × ℝ → ℝ} {K : ℝ} (h : branchStep_cap W f K) {p p' : (Site l → ℝ) × ℝ}
    (hp : p ∈ W) (hp' : p' ∈ W) :
    |f p' - f p| ≤ K * (‖p'.1 - p.1‖ + |p'.2 - p.2|) := by
  obtain ⟨hT, hfc, hfb⟩ := h
  have hd : ∀ q ∈ W, DifferentiableAt ℝ f q := fun q hq =>
    (hfc.contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_num)
  have h1 := hWc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd (fun q hq => by
    have := hfb q hq 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this) hp hp'
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left ((be_W p 1).2.2 p') hT)

/-- The size of one step of the grid under the draw bound: at most `2 mesh^{5/12}`. -/
theorem rowExpStep_size (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hmesh1 : g.mesh ≤ 1) (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hin : i < n)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) :
    ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤
        (gridTime g (i + 1) - gridTime g i) ^ (5 / 12 : ℝ) ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + |gridTime g (i + 1) - gridTime g i| ≤
        2 * g.mesh ^ (5 / 12 : ℝ) := by
  obtain ⟨hh0, hhmesh⟩ := passDiagPath_time_step g i
  set h : ℝ := gridTime g (i + 1) - gridTime g i with hh
  set vn : ℝ := g.stepVarN γ i with hvn
  have hvn0 : 0 ≤ vn := (stb_stepVar g hγ.le i).1
  have hvh : vn ≤ h := by
    refine (stb_stepVar g hγ.le i).2.trans (mul_le_of_le_one_left hh0 ?_)
    refine le_trans ?_ hγ1
    unfold remVar
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i)))
  have hh1 : h ≤ 1 := hhmesh.trans hmesh1
  have hdZn : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ vn ^ (5 / 12 : ℝ) := by
    rw [gridX_succ_sub g γ i hin ω]
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hvn0 _)).2 fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_lt_of_le hvn0 with h0 | h0
    · rw [← hvn, ← h0, Real.sqrt_zero, zero_mul]
      exact Real.rpow_nonneg le_rfl _
    · refine (mul_le_mul_of_nonneg_left (hdraw y) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]
      norm_num
  have hdZh := hdZn.trans (Real.rpow_le_rpow hvn0 hvh (by norm_num))
  have hh512 : h ≤ h ^ (5 / 12 : ℝ) := by
    rcases eq_or_lt_of_le hh0 with h0 | h0
    · rw [← h0]
      exact Real.rpow_nonneg le_rfl _
    · have := Real.rpow_le_rpow_of_exponent_ge h0 hh1 (show (5 / 12 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
  refine ⟨hdZh, ?_⟩
  rw [abs_of_nonneg hh0]
  have h1 := Real.rpow_le_rpow hh0 hhmesh (show (0 : ℝ) ≤ 5 / 12 by norm_num)
  linarith

/-- One step of a real function `f` of the state `(Z, s)` along the grid path, with a cap `K` on a
convex open set containing the two states: the increment is at most the generator over the step, the
martingale and second-order increments of the draw, and the remainder
`2(2 + l²)K mesh^{1/4}` per unit time. Here `F` is a matrix observable with the entry `f(·, s_i)`
at `(x, x)`. -/
theorem rowExpStep_step (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hmesh1 : g.mesh ≤ 1) (ω : GridSpace (Site l) n Ωs) {i : ℕ} (hin : i < n)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)))
    {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W) (hWc : Convex ℝ W)
    {f : (Site l → ℝ) × ℝ → ℝ} {K : ℝ} (hf : branchStep_cap W f K)
    (hp : (gridX g γ i ω, gridTime g i) ∈ W) (hp' : (gridX g γ (i + 1) ω, gridTime g (i + 1)) ∈ W)
    (F : (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (x : Site l)
    (hF : ∀ Z, F Z x x = ((f (Z, gridTime g i) : ℝ) : ℂ)) :
    f (gridX g γ (i + 1) ω, gridTime g (i + 1)) ≤ f (gridX g γ i ω, gridTime g i) +
      (gridTime g (i + 1) - gridTime g i) *
        ((gen γ (fun q => ((f q : ℝ) : ℂ)) (gridX g γ i ω, gridTime g i)).re +
          2 * (2 + (l : ℝ) ^ 2) * K * g.mesh ^ (1 / 4 : ℝ)) +
      (((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) * ∑ y, ((drawAt ω i y : ℝ) : ℂ) *
        fderiv ℝ (fun Z => F Z x x) (gridX g γ i ω) (Pi.single y 1)).re +
      (((g.stepVarN γ i / 2 : ℝ) : ℂ) * ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
          (stageHess F (gridX g γ i ω) x x *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
        (stageHess F (gridX g γ i ω) x x).trace)).re := by
  obtain ⟨hh0, hhmesh⟩ := passDiagPath_time_step g i
  obtain ⟨hdZh, -⟩ := rowExpStep_size g hγ hγ1 hmesh1 ω hin hdraw
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i) with hpdef
  set p' : (Site l → ℝ) × ℝ := (gridX g γ (i + 1) ω, gridTime g (i + 1)) with hpdef'
  set h : ℝ := gridTime g (i + 1) - gridTime g i with hh
  set vn : ℝ := g.stepVarN γ i with hvn
  have hvn0 : 0 ≤ vn := (stb_stepVar g hγ.le i).1
  have hmesh0 : 0 ≤ g.mesh := hh0.trans hhmesh
  have hh1 : h ≤ 1 := hhmesh.trans hmesh1
  have hs : p.2 ≤ p'.2 := sub_nonneg.1 hh0
  have hc := rowExpStep_ofReal hW hf
  have hv := rs_var γ hs hγ.le
  have hvar : remVar γ p.2 - remVar γ p'.2 = vn := (stb_stepVar_eq g γ i).symm
  rw [hvar] at hv
  have hE := branch_step_taylor (X := fun q => ((f q : ℝ) : ℂ)) (W := W) (p := p) (q := p') (γ := γ)
    (K := K) (v := vn) hW hWc hc.2.1 hp hp'
    (fun r hr => ⟨hc.2.2 r hr 2 (by norm_num), hc.2.2 r hr 3 le_rfl⟩) hγ.le hh0 hh1 hv
  have hfun : (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) = fun Z => F Z x x := funext fun Z => (hF Z).symm
  have hdZ : p'.1 - p.1 = fun y => Real.sqrt vn * drawAt ω i y := gridX_succ_sub g γ i hin ω
  rw [hfun] at hE
  have hlin : fderiv ℝ (fun Z => F Z x x) p.1 (p'.1 - p.1) =
      ((Real.sqrt vn : ℝ) : ℂ) * ∑ y, ((drawAt ω i y : ℝ) : ℂ) *
        fderiv ℝ (fun Z => F Z x x) (gridX g γ i ω) (Pi.single y 1) := by
    conv_lhs => rw [← Finset.univ_sum_single (p'.1 - p.1)]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y ((p'.1 - p.1) y) = (p'.1 - p.1) y • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul, hdZ, ← mul_assoc]
    push_cast
    rfl
  have hsq : ((Real.sqrt vn : ℝ) : ℂ) * ((Real.sqrt vn : ℝ) : ℂ) = (vn : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvn0]
  have hquad : iteratedFDeriv ℝ 2 (fun Z => F Z x x) p.1 (fun _ => p'.1 - p.1) =
      (vn : ℂ) * ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
        (stageHess F (gridX g γ i ω) x x *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ))) := by
    rw [iteratedFDeriv_two_apply, rs_bilin]
    simp only [dotProduct, mulVec, Finset.mul_sum, stageHess, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [hdZ, ← hsq]
    push_cast
    ring
  have htr : ∑ y, iteratedFDeriv ℝ 2 (fun Z => F Z x x) p.1 (fun _ => Pi.single y 1) =
      (stageHess F (gridX g γ i ω) x x).trace := by
    simp only [Matrix.trace, Matrix.diag, stageHess, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [hlin, hquad, htr] at hE
  -- the remainder
  have hK0 : 0 ≤ K := hf.1
  have hβ : remVar γ p.2 ≤ 1 := by
    refine le_trans ?_ hγ1
    unfold remVar
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i)))
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ.le (Real.exp_pos _).le
  have hrem : (2 + Fintype.card (Site l) * remVar γ p.2) * K *
      (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) ≤
      h * (2 * (2 + (l : ℝ) ^ 2) * K * g.mesh ^ (1 / 4 : ℝ)) := by
    have h14 : 0 ≤ g.mesh ^ (1 / 4 : ℝ) := Real.rpow_nonneg hmesh0 _
    have hpow : ∀ e : ℝ, 5 / 4 ≤ e → h ^ e ≤ h * g.mesh ^ (1 / 4 : ℝ) := by
      intro e he
      rcases eq_or_lt_of_le hh0 with h0 | h0
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · have h1 := Real.rpow_le_rpow_of_exponent_ge h0 hh1 he
        refine h1.trans ?_
        rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh0 hhmesh (by norm_num)) hh0
    have h1 : ‖p'.1 - p.1‖ ^ 3 ≤ h * g.mesh ^ (1 / 4 : ℝ) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hdZh 3).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh0]
      exact hpow _ (by norm_num)
    have h2 : (p'.2 - p.2) ^ (3 / 2 : ℝ) ≤ h * g.mesh ^ (1 / 4 : ℝ) := hpow _ (by norm_num)
    have h3 : (2 + Fintype.card (Site l) * remVar γ p.2) * K ≤ (2 + (l : ℝ) ^ 2) * K := by
      refine mul_le_mul_of_nonneg_right ?_ hK0
      rw [stb_card]
      have := mul_le_mul_of_nonneg_left hβ (sq_nonneg (l : ℝ))
      linarith
    have h4 : 0 ≤ (2 + (l : ℝ) ^ 2) * K := by positivity
    calc _ ≤ (2 + (l : ℝ) ^ 2) * K * (h * g.mesh ^ (1 / 4 : ℝ) + h * g.mesh ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul h3 (add_le_add h1 h2) ?_ h4
          have := Real.rpow_nonneg hh0 (3 / 2 : ℝ)
          have h5 : 0 ≤ (p'.2 - p.2) ^ (3 / 2 : ℝ) := this
          positivity
      _ = _ := by ring
  have hre := (Complex.re_le_norm _).trans (hE.trans hrem)
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  have hg : (((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => ((f q : ℝ) : ℂ)) p).re =
      h * (gen γ (fun q => ((f q : ℝ) : ℂ)) p).re := Complex.re_ofReal_mul _ _
  rw [hg] at hre
  set D : ℂ := (fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
    (stageHess F (gridX g γ i ω) x x *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) with hD
  have e1 : (1 / 2 : ℂ) * ((vn : ℂ) * D - (vn : ℂ) * (stageHess F (gridX g γ i ω) x x).trace) =
      ((vn / 2 : ℝ) : ℂ) * (D - (stageHess F (gridX g γ i ω) x x).trace) := by
    push_cast
    ring
  rw [e1] at hre
  linarith

/-! ### The sizes and the branch at a node -/

section Node

omit Ωs

/-- The size of the data at a node: `S = (C_d + 18)V^{A + D_* + 9}`. -/
def rowExpStep_S (Cd A DS V : ℝ) : ℝ := (Cd + 18) * V ^ (A + DS + 9)

/-- The radius of the ball at a node on which the row functionals have caps:
`(150S⁴)⁻¹ · V^{−18}ρ/(1000 · 4/3)`. -/
def rowExpStep_rad (Cd A DS V ρ : ℝ) : ℝ :=
  (150 * rowExpStep_S Cd A DS V ^ 4)⁻¹ * (1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ)

/-- The facts at a node `p = (Z, s)` of a stage used for one step of the row functionals: the branch
`ν` from the root `ν₀`, the state of the drift bounds, and the sizes of the functionals on the ball
of radius `r`, for every weight with `Z_h ≤ 𝔪^{D_*+4}`. -/
structure RowExpStep_Node (H0 : Matrix (Site l) (Site l) ℂ) (E Y ρ 𝔪 𝔟 a DS S r : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) : Prop where
  state : BranchState' H0 E (1 / 𝔪) Y a (4 / 3) 𝔪 ν
    {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} p
  small : (baseBranch H0 E (1 / 𝔪) Y ν p).J 0 ≤
    (baseBranch H0 E (1 / 𝔪) Y ν p).m * 𝔟 ^ (-(dExp / 12))
  β_le_one : (baseBranch H0 E (1 / 𝔪) Y ν p).β ≤ 1
  β_le_m : (baseBranch H0 E (1 / 𝔪) Y ν p).β ≤ (baseBranch H0 E (1 / 𝔪) Y ν p).m
  y_le : ∀ x, (baseBranch H0 E (1 / 𝔪) Y ν p).y x ≤ 3 / 2
  node : ν p = ν₀
  step : ∀ q : (Site l → ℝ) × ℝ, ‖q.1 - p.1‖ + |q.2 - p.2| < r →
    baseStep H0 E (1 / 𝔪) ρ q ν₀ = some (ν q)
  caps : ∀ δ ζ b τ R : ℝ, 0 ≤ δ * ζ → δ * ζ ≤ 1 → 0 < b → b ≤ 1 → 0 ≤ τ → τ ≤ 1 → 1 ≤ R →
    rowExpHigh_Z (baseBranch H0 E (1 / 𝔪) Y ν p) (fun x z =>
      rowH δ ζ b (rDist (baseBranch H0 E (1 / 𝔪) Y ν p) R x z)) ≤ 𝔪 ^ (DS + 4) →
    RowExpCaps_Pt H0 E (1 / 𝔪) Y δ ζ b τ S r ν {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} p
      (rDist (baseBranch H0 E (1 / 𝔪) Y ν p) R)

/-- The distance on the torus of side `l` is at most `l`. -/
private theorem rs_dist_le (x z : Site l) : (torusDist x z : ℝ) ≤ l := by
  have h : torusDist x z ≤ l := by
    unfold torusDist cyclicDist
    refine max_le ?_ ?_
    · exact (min_le_left _ _).trans (ZMod.val_lt _).le
    · exact (min_le_left _ _).trans (ZMod.val_lt _).le
  exact_mod_cast h

/-- `h|G_xz| ≤ 2𝔪^{D_*+4}V³` at a state with `Z_h ≤ 𝔪^{D_*+4}` and `y ≥ 1/2`, where `G` is the
unscaled resolvent. -/
private theorem rs_weight {H0 : Matrix (Site l) (Site l) ℂ} {E Y 𝔪 DS : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {p : (Site l → ℝ) × ℝ} (hY : 0 < Y) (h𝔪 : 1 ≤ 𝔪)
    (hDS : 0 ≤ DS) (hβ1 : Y ^ 2 * remVar (1 / 𝔪) p.2 ≤ 1)
    (hβV : (remVar (1 / 𝔪) p.2)⁻¹ ≤ (l : ℝ) ^ 2) (hY1 : 1 / Y ≤ (l : ℝ) ^ 2)
    (hy : ∀ x, 1 / 2 ≤ (baseBranch H0 E (1 / 𝔪) Y ν p).y x) {w : Site l → Site l → ℝ}
    (hw : ∀ x z, 0 ≤ w x z)
    (hZ : rowExpHigh_Z (baseBranch H0 E (1 / 𝔪) Y ν p) w ≤ 𝔪 ^ (DS + 4)) (x z : Site l) :
    w x z * ‖baseBranch_G H0 E (1 / 𝔪) ν p x z‖ ≤ 2 * 𝔪 ^ (DS + 4) * ((l : ℝ) ^ 2) ^ 3 := by
  set d := baseBranch H0 E (1 / 𝔪) Y ν p with hd
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := one_le_pow₀ hl1
  have hrem : 0 < remVar (1 / 𝔪) p.2 := mul_pos (by positivity) (Real.exp_pos _)
  have hβ : 0 < d.β := mul_pos (pow_pos hY 2) hrem
  have hβ1' : d.β ≤ 1 := hβ1
  have hM : 1 ≤ 𝔪 ^ (DS + 4) := Real.one_le_rpow h𝔪 (by linarith)
  -- the entry of `C`
  have h1 : (w x z * ‖d.C x z‖) ^ 2 ≤ 𝔪 ^ (DS + 4) * (V * d.β) := by
    have h2 : ∑ x, ∑ z, w x z ^ 2 * ‖d.C x z‖ ^ 2 ≤ 𝔪 ^ (DS + 4) * (V * d.β) := by
      unfold rowExpHigh_Z at hZ
      rwa [div_le_iff₀ (mul_pos (by linarith) hβ)] at hZ
    refine le_trans ?_ h2
    rw [mul_pow]
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ z, w x z ^ 2 * ‖d.C x z‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ x))
    exact Finset.single_le_sum (f := fun z => w x z ^ 2 * ‖d.C x z‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ z)
  have h2 : w x z * ‖d.C x z‖ ≤ 𝔪 ^ (DS + 4) * V := by
    have h3 : (w x z * ‖d.C x z‖) ^ 2 ≤ (𝔪 ^ (DS + 4) * V) ^ 2 := by
      refine h1.trans ?_
      have h4 : V * d.β ≤ V * 1 := mul_le_mul_of_nonneg_left hβ1' (by linarith)
      calc 𝔪 ^ (DS + 4) * (V * d.β) ≤ 𝔪 ^ (DS + 4) * (V * 1) :=
            mul_le_mul_of_nonneg_left h4 (by linarith)
        _ = 𝔪 ^ (DS + 4) * V := by ring
        _ ≤ (𝔪 ^ (DS + 4) * V) ^ 2 := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hM hV1)
            two_ne_zero
    exact le_of_sq_le_sq h3 (by positivity)
  -- the unscaled resolvent
  have h3 : ‖baseBranch_G H0 E (1 / 𝔪) ν p x z‖ ≤ 2 * (V * V) * ‖d.C x z‖ := by
    have e1 : ‖d.C x z‖ = d.β * Real.sqrt (d.y x) * (Y⁻¹ * ‖baseBranch_G H0 E (1 / 𝔪) ν p x z‖) *
        Real.sqrt (d.y z) := by
      change ‖(d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) *
        ((((Y⁻¹ : ℝ) : ℂ) • baseBranch_G H0 E (1 / 𝔪) ν p) x z) * (Real.sqrt (d.y z) : ℂ)‖ = _
      rw [norm_mul, norm_mul, norm_mul, Matrix.smul_apply, smul_eq_mul, norm_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos hβ, abs_of_pos (inv_pos.2 hY)]
    have e2 : 1 / 2 ≤ Real.sqrt (d.y x) * Real.sqrt (d.y z) := by
      have h4 := mul_le_mul (Real.sqrt_le_sqrt (hy x)) (Real.sqrt_le_sqrt (hy z))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt (by norm_num)] at h4
    set G := ‖baseBranch_G H0 E (1 / 𝔪) ν p x z‖ with hG
    have hG0 : 0 ≤ G := norm_nonneg _
    have e3 : d.β * Y⁻¹ = Y * remVar (1 / 𝔪) p.2 := by
      change Y ^ 2 * remVar (1 / 𝔪) p.2 * Y⁻¹ = _
      field_simp
    have e4 : 1 ≤ V * V * (d.β * Y⁻¹) := by
      rw [e3]
      have h5 : 1 ≤ V * Y := by
        rw [div_le_iff₀ hY] at hY1
        exact hY1
      have h6 : 1 ≤ V * remVar (1 / 𝔪) p.2 := by
        rw [inv_le_iff_one_le_mul₀ hrem] at hβV
        exact hβV
      calc (1 : ℝ) ≤ (V * Y) * (V * remVar (1 / 𝔪) p.2) := one_le_mul_of_one_le_of_one_le h5 h6
        _ = _ := by ring
    calc G = 1 * G := (one_mul G).symm
      _ ≤ (V * V * (d.β * Y⁻¹)) * (2 * (Real.sqrt (d.y x) * Real.sqrt (d.y z))) * G := by
          refine mul_le_mul_of_nonneg_right ?_ hG0
          exact one_le_mul_of_one_le_of_one_le e4 (by linarith)
      _ = 2 * (V * V) * ‖d.C x z‖ := by rw [e1]; ring
  calc w x z * ‖baseBranch_G H0 E (1 / 𝔪) ν p x z‖ ≤ w x z * (2 * (V * V) * ‖d.C x z‖) :=
        mul_le_mul_of_nonneg_left h3 (hw x z)
    _ = 2 * (V * V) * (w x z * ‖d.C x z‖) := by ring
    _ ≤ 2 * (V * V) * (𝔪 ^ (DS + 4) * V) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- The facts at a node from the hypotheses of the one-step expansion (§14.2) at a state with
`y ∈ [1/2, 3/2]`. -/
theorem rowExpStep_node {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A) (hbr : stepTestBound_Branch Cd A)
    {a₀ DS : ℝ} (ha₀ : 0 < a₀) (hDS : 0 ≤ DS) {H0 : Matrix (Site l) (Site l) ℂ}
    {E Y ρ 𝔪 𝔟 P : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (hP : PassDiagNode_Pt H0 E (1 / 𝔪) Y ρ ((l : ℝ) ^ 2) 𝔟 a₀ P (𝔟 ^ (-(dExp / 12))) p ν₀)
    (h𝔪2 : 2 ≤ 𝔪) (h𝔟2 : 𝔟 ≤ 2 * 𝔪) (h𝔪V : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2) (hY1 : Y ^ 2 ≤ 𝔪) (hY2 : 1 / Y ≤ 𝔪)
    (hp : 0 ≤ p.2) (hy1 : ∀ x, (baseData H0 E (1 / 𝔪) Y p ν₀).y x ≤ 3 / 2)
    (hy2 : ∀ x, 1 / 2 ≤ (baseData H0 E (1 / 𝔪) Y p ν₀).y x) :
    RowExpStep_Node H0 E Y ρ 𝔪 𝔟 (2 * a₀) DS (rowExpStep_S Cd A DS ((l : ℝ) ^ 2))
      (rowExpStep_rad Cd A DS ((l : ℝ) ^ 2) ρ) p ν₀ (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀) := by
  have hY := hP.Y_pos
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  obtain ⟨hbranch, hpU, hνp, hstep, -, hder⟩ := hbr l H0 E (1 / 𝔪) ((l : ℝ) ^ 2) ρ p ν₀ hP.realSym
    hγ le_rfl hP.beta_le hP.root hP.inv hP.cap hP.ρ_pos hP.ρ_le
  set V : ℝ := (l : ℝ) ^ 2 with hV
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  have hνp' : ν p = ν₀ := hνp
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := one_le_pow₀ hl1
  have hV0 : 0 < V := by linarith
  have h𝔪k : ∀ k : ℕ, k ≤ 64 → 𝔪 ^ k ≤ V := fun k hk =>
    (pow_le_pow_right₀ h𝔪1 hk).trans h𝔪V
  have h𝔪V1 : 𝔪 ≤ V := by simpa using h𝔪k 1 (by norm_num)
  -- the size `S` and the radius
  set S := rowExpStep_S Cd A DS V with hS
  have hSmul : ∀ {C e : ℝ}, 0 ≤ C → C ≤ Cd + 18 → e ≤ A + DS + 9 → C * V ^ e ≤ S := by
    intro C e h0 h1 h2
    exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hV1 h2) (Real.rpow_nonneg hV0.le _)
      (by linarith)
  have hVS : V ≤ S := by
    have := hSmul (C := 1) (e := 1) zero_le_one (by linarith) (by linarith)
    rwa [Real.rpow_one, one_mul] at this
  have hS1 : 1 ≤ S := hV1.trans hVS
  set r₀ : ℝ := 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ with hr₀
  set r := rowExpStep_rad Cd A DS V ρ with hr
  have hr₀0 : 0 < r₀ := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hV0 _)) hP.ρ_pos
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hV18' : V ^ (-18 : ℝ) ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have hV180 : 0 < V ^ (-18 : ℝ) := Real.rpow_pos_of_pos hV0 _
  have hρV : ρ ≤ V⁻¹ := by
    refine hP.ρ_le.trans (le_trans ?_ hV18')
    exact mul_le_of_le_one_left hV180.le (by norm_num)
  have hρ1 : ρ ≤ 1 := hρV.trans (inv_le_one_of_one_le₀ hV1)
  have hr₀1 : r₀ ≤ 1 / 1000 := by
    calc r₀ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
          rw [hr₀]
          have := hP.ρ_pos
          gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hS4 : 1 ≤ 150 * S ^ 4 := by
    have := one_le_pow₀ (n := 4) hS1
    linarith
  have hrr : r ≤ r₀ := mul_le_of_le_one_left hr₀0.le (inv_le_one_of_one_le₀ hS4)
  have hr0 : 0 < r := mul_pos (inv_pos.2 (by positivity)) hr₀0
  have hSr : 150 * S ^ 4 * r ≤ 1 := by
    have e : 150 * S ^ 4 * r = r₀ := by
      rw [hr, rowExpStep_rad, ← hS, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [e]
    linarith
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  obtain ⟨hWo, hWc, hWn⟩ := be_W p r
  have hpW : p ∈ W := by
    change ‖p.1 - p.1‖ + |p.2 - p.2| < r
    simpa using hr0
  have hWU : W ⊆ {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r₀} := fun q hq => lt_of_lt_of_le hq hrr
  have hbranchW : IsBranch' H0 E (1 / 𝔪) ν W :=
    ⟨hWo, hbranch.2.1.mono hWU, fun q hq => hbranch.2.2 q (hWU hq)⟩
  -- the data at the node
  have ed : baseBranch H0 E (1 / 𝔪) Y ν p = baseData H0 E (1 / 𝔪) Y p ν₀ := by
    change baseData H0 E (1 / 𝔪) Y p (ν p) = _
    rw [hνp']
  have hmass := passDiagNode_mass_pos hP.γ_pos hP.Y_pos (Y := Y) hP.root
  have hinv : InvBound (baseData H0 E (1 / 𝔪) Y p ν₀) (4 / 3) := by
    obtain ⟨-, -, eQ, -⟩ := passDiagCaps_base_eq H0 E (1 / 𝔪) hP.Y_pos p ν₀
    obtain ⟨x₀⟩ : Nonempty (Site l) := inferInstance
    have h1 := (invBound_iff_opNormLe (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p)
      (4 / 3) (div_pos (mul_pos hP.γ_pos (Real.exp_pos _)) (one_div_pos.2 hP.γ_pos))
      (fun z => hP.root.2.2 z)).1 hP.inv
    refine (invBound_iff_opNormLe _ (4 / 3) (hmass x₀).1 fun z => (hmass z).2.1).2 ?_
    rw [eQ]
    exact h1
  have hsize : PolySize (baseData H0 E (1 / 𝔪) Y p ν₀) 𝔪 (2 * a₀) := by
    have h𝔟0 : 0 < 𝔟 := zero_lt_one.trans hP.one_lt
    have h1 : 𝔟 ^ a₀ ≤ 𝔪 ^ (2 * a₀) := by
      have h2 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      rw [Real.rpow_mul h𝔪0.le]
      exact Real.rpow_le_rpow h𝔟0.le h2 ha₀.le
    have h3 : 𝔪 ^ (-(2 * a₀)) ≤ 𝔟 ^ (-a₀) := by
      rw [Real.rpow_neg h𝔪0.le, Real.rpow_neg h𝔟0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h𝔟0 _) h1
    obtain ⟨g1, g2, g3, g4⟩ := hP.size
    exact ⟨g1.trans h1, fun x => ⟨h3.trans (g2 x).1, (g2 x).2.trans h1⟩, h3.trans g3, g4.trans h1⟩
  have hrem : 0 < remVar (1 / 𝔪) p.2 := mul_pos hγ (Real.exp_pos _)
  have hrem1 : remVar (1 / 𝔪) p.2 ≤ 1 / 𝔪 := by
    unfold remVar
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hp))
  have hβ1 : Y ^ 2 * remVar (1 / 𝔪) p.2 ≤ 1 := by
    calc Y ^ 2 * remVar (1 / 𝔪) p.2 ≤ 𝔪 * (1 / 𝔪) := mul_le_mul hY1 hrem1 hrem.le h𝔪0.le
      _ = 1 := by field_simp
  have hYm : Y ≤ 𝔪 := by
    rcases le_total Y 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 two_ne_zero).trans hY1
  have hm1 : 1 ≤ 1 / (1 / 𝔪 * Y) := by
    rw [le_div_iff₀ (mul_pos hγ hY), one_mul, one_div, inv_mul_le_iff₀ h𝔪0, mul_one]
    exact hYm
  obtain ⟨hprim, -⟩ := be_prim hP.realSym hγ le_rfl hP.beta_le hP.root hP.cap hρV hCd hA hbranchW
    (fun q hq => by
      have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < r := hq
      have h2 := norm_nonneg (q.1 - p.1)
      linarith) (fun q hq => (hstep q (hWU hq)).2) (fun q hq => hder q (hWU hq))
  refine ⟨⟨hP.realSym, hγ, hY, by linarith, hbranchW, hpW, by rw [ed]; exact hinv,
    by rw [ed]; exact hsize⟩, by rw [ed, mul_comm]; exact hP.small, by rw [ed]; exact hβ1,
    by rw [ed]; exact hβ1.trans hm1, by rw [ed]; exact hy1, hνp', fun q hq => (hstep q (hWU hq)).1,
    ?_⟩
  intro δ ζ b τ R hδ hδ1 hb0 hb1 hτ0 hτ1 hR hZ
  have hRpos : 0 < R := by linarith
  have hh0 : 0 ≤ (baseBranch H0 E (1 / 𝔪) Y ν p).h := by rw [ed]; exact (hmass 0).1.le
  have hh1 : (baseBranch H0 E (1 / 𝔪) Y ν p).h ≤ 1 := by
    have h1 : 0 < 1 / (1 / 𝔪 * Y) := by linarith
    change Y ^ 2 * remVar (1 / 𝔪) p.2 / (1 / (1 / 𝔪 * Y)) ≤ 1
    rw [div_le_one h1]
    exact hβ1.trans hm1
  have hlen0 : ∀ x z, 0 ≤ rDist (baseBranch H0 E (1 / 𝔪) Y ν p) R x z := fun x z =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hRpos.le
  have hl2 : (l : ℝ) ≤ V := le_self_pow₀ hl1 two_ne_zero
  refine ⟨⟨V, (Cd + 16) * V ^ (A + 2), hprim, hVS, hSmul (by linarith) (by linarith) (by linarith)⟩,
    hP.realSym, hWc, hpW, fun q hq => (hWn q).trans (le_of_lt hq), hSr, by rw [stb_card]; exact hVS,
    hγ, hY, ?_, ?_, hlen0, fun x => ?_, fun x y z => ?_, hδ, fun x z => ?_, hb0, hb1, hτ0, hτ1,
    fun x z => ?_⟩
  · refine le_trans ?_ ((h𝔪k 2 (by norm_num)).trans hVS)
    have e : 1 / (1 / 𝔪 * Y) = 𝔪 * (1 / Y) := by field_simp
    rw [e, sq]
    exact mul_le_mul_of_nonneg_left hY2 h𝔪0.le
  · refine le_trans ?_ ((h𝔪k 2 (by norm_num)).trans hVS)
    rw [← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) hY2 2
  · simp [rDist, RespData.rho, torusDist_self]
  · have h : (torusDist x z : ℝ) ≤ torusDist x y + torusDist y z := by
      exact_mod_cast Return.transferSquares_torusDist_triangle x y z
    simp only [rDist, RespData.rho]
    rw [← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) hRpos.le
  · have h1 : rDist (baseBranch H0 E (1 / 𝔪) Y ν p) R x z ≤ l := by
      unfold rDist RespData.rho
      rw [div_le_iff₀ hRpos]
      have h2 : Real.sqrt (baseBranch H0 E (1 / 𝔪) Y ν p).h ≤ 1 :=
        Real.sqrt_le_one.2 hh1
      calc (torusDist x z : ℝ) * Real.sqrt (baseBranch H0 E (1 / 𝔪) Y ν p).h ≤ l * 1 :=
            mul_le_mul (rs_dist_le x z) h2 (Real.sqrt_nonneg _) (by linarith)
        _ ≤ l * R := mul_le_mul_of_nonneg_left hR (by linarith)
    calc δ * ζ * rDist (baseBranch H0 E (1 / 𝔪) Y ν p) R x z ≤ 1 * l :=
          mul_le_mul hδ1 h1 (hlen0 x z) zero_le_one
      _ ≤ S := by rw [one_mul]; exact hl2.trans hVS
  · have h1 := rs_weight (H0 := H0) (E := E) (ν := ν) (DS := DS) hY h𝔪1 hDS hβ1 hP.beta_le
      (hY2.trans h𝔪V1) (by rw [ed]; exact hy2)
      (w := fun x z => rowH δ ζ b (rDist (baseBranch H0 E (1 / 𝔪) Y ν p) R x z))
      (fun x z => (rowExpWeight_rowH_pos _ _ _ _).le) hZ x z
    refine h1.trans ?_
    have h2 : 𝔪 ^ (DS + 4) ≤ V ^ (DS + 4) := Real.rpow_le_rpow h𝔪0.le h𝔪V1 (by linarith)
    have h3 : V ^ (DS + 4) * V ^ 3 = V ^ (DS + 7) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hV0]
      congr 1
      push_cast
      ring
    calc 2 * 𝔪 ^ (DS + 4) * V ^ 3 ≤ 2 * V ^ (DS + 4) * V ^ 3 := by gcongr
      _ = 2 * V ^ (DS + 7) := by rw [← h3]; ring
      _ ≤ S := hSmul (by norm_num) (by linarith) (by linarith)

end Node

/-! ### The caps of the functionals and the size of the remainder -/

omit Ωs in
/-- The three functionals of §14.5 have caps `cS^k` at a node. -/
theorem rowExpStep_caps : ∃ (c : ℝ) (k : ℕ), 1 ≤ c ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y δ ζ b τ S r : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (W : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
    (rr : Site l → Site l → ℝ), RowExpCaps_Pt H0 E γ Y δ ζ b τ S r ν W p rr →
      (∀ x : Site l, branchStep_cap W
        (rowExpColumn_F H0 E γ Y ν δ ζ b τ rr 1 (fun _ => 1) p.2 x) (c * S ^ k)) ∧
      (∀ 𝔪 j₀ : ℝ, 0 ≤ 𝔪 → 𝔪 ^ (0.01 : ℝ) * Real.exp (-(p.2 - j₀)) ≤ S → ∀ x : Site l,
        branchStep_cap W (rowExpColumn_F H0 E γ Y ν δ ζ b τ rr 2 (rowB4 𝔪 j₀) p.2 x)
          (c * S ^ k)) ∧
      branchStep_cap W (rowExpHigh_F H0 E γ Y ν δ ζ b rr p.2) (c * S ^ k) := by
  obtain ⟨c₁, k₁, hc₁, h₁⟩ := rowExpCaps_row
  obtain ⟨c₂, k₂, hc₂, h₂⟩ := rowExpCaps_fourth
  obtain ⟨c₃, k₃, hc₃, h₃⟩ := rowExpCaps_high
  refine ⟨c₁ + c₂ + c₃, k₁ + k₂ + k₃, by linarith, ?_⟩
  intro l _ H0 E γ Y δ ζ b τ S r ν W p rr h
  have hS1 : 1 ≤ S := by
    obtain ⟨V, T, hp, hV, -⟩ := h.prim
    exact hp.one_le.trans hV
  have hmono : ∀ {c : ℝ} {k : ℕ}, 0 ≤ c → c ≤ c₁ + c₂ + c₃ → k ≤ k₁ + k₂ + k₃ →
      c * S ^ k ≤ (c₁ + c₂ + c₃) * S ^ (k₁ + k₂ + k₃) := fun h0 h1 h2 =>
    mul_le_mul h1 (pow_le_pow_right₀ hS1 h2) (by positivity) (by linarith)
  exact ⟨fun x => be_cap_mono (h₁ l H0 E γ Y δ ζ b τ S r ν W p rr h x)
      (hmono (by linarith) (by linarith) (by omega)),
    fun 𝔪 j₀ h𝔪 hB x => be_cap_mono (h₂ l H0 E γ Y δ ζ b τ S r ν W p rr h 𝔪 j₀ h𝔪 hB x)
      (hmono (by linarith) (by linarith) (by omega)),
    be_cap_mono (h₃ l H0 E γ Y δ ζ b τ S r ν W p rr h)
      (hmono (by linarith) (by linarith) (by omega))⟩

omit l n Ωs in
/-- A polynomial in `V` times `mesh^{1/4}` is at most `V^{−2}` on a fine grid. -/
private theorem rs_mesh {C e V mesh Ag : ℝ} (hV1 : 1 ≤ V)
    (hV : C ≤ V) (hmesh0 : 0 ≤ mesh) (hmesh : mesh ≤ V ^ (-Ag)) (hAg : 4 * (e + 3) ≤ Ag) :
    C * V ^ e * mesh ^ (1 / 4 : ℝ) ≤ V ^ (-(2 : ℝ)) := by
  have hV0 : 0 < V := by linarith
  have h1 : mesh ^ (1 / 4 : ℝ) ≤ V ^ (-(e + 3)) := by
    refine (Real.rpow_le_rpow hmesh0 hmesh (by norm_num)).trans ?_
    rw [← Real.rpow_mul hV0.le]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hVe : 0 ≤ V ^ e := Real.rpow_nonneg hV0.le _
  calc C * V ^ e * mesh ^ (1 / 4 : ℝ) ≤ V * V ^ e * V ^ (-(e + 3)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hV hVe) h1 (Real.rpow_nonneg hmesh0 _)
          (mul_nonneg hV0.le hVe)
    _ = V ^ (-(2 : ℝ)) := by
        nth_rewrite 1 [← Real.rpow_one V]
        rw [← Real.rpow_add hV0, ← Real.rpow_add hV0]
        congr 1
        ring

omit l n Ωs in
/-- On a fine grid the step stays in the ball of the node, and the remainder and the first-order
increments of the functionals are at most `V^{−2}`. -/
theorem rowExpStep_mesh {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A) {DS aρ c : ℝ} (hDS : 0 ≤ DS)
    (haρ : 0 ≤ aρ) (hc : 1 ≤ c) (k : ℕ) : ∃ Ag₀ V₀ : ℝ, 0 ≤ Ag₀ ∧ ∀ V mesh Ag : ℝ, 1 ≤ V →
      V₀ ≤ V → Ag₀ ≤ Ag → 0 ≤ mesh → mesh ≤ V ^ (-Ag) →
      mesh ≤ V ^ (-(2 : ℝ)) ∧
      2 * mesh ^ (5 / 12 : ℝ) < rowExpStep_rad Cd A DS V (V ^ (-aρ)) ∧
      2 * (2 + V) * (c * rowExpStep_S Cd A DS V ^ k) * mesh ^ (1 / 4 : ℝ) ≤ V ^ (-(2 : ℝ)) ∧
      c * rowExpStep_S Cd A DS V ^ k * (2 * mesh ^ (5 / 12 : ℝ)) ≤ V ^ (-(2 : ℝ)) := by
  set e₀ := A + DS + 9 with he₀
  have he₀0 : 0 ≤ e₀ := by linarith
  set C₁ := 6 * c * (Cd + 18) ^ k with hC₁
  set C₂ := 2 * (150 * (Cd + 18) ^ 4 * (1000 * (4 / 3))) with hC₂
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨4 * (e₀ * k + 1 + 3) + 4 * (e₀ * 4 + 18 + aρ + 3), max C₁ (max C₂ 2), by positivity, ?_⟩
  intro V mesh Ag hV1 hV hAg hmesh0 hmesh
  simp only [max_le_iff] at hV
  obtain ⟨hV2, hV3, hV4⟩ := hV
  have hV0 : 0 < V := by linarith
  have hAg1 : 4 * (e₀ * k + 1 + 3) ≤ Ag := by
    have : 0 ≤ 4 * (e₀ * 4 + 18 + aρ + 3) := by positivity
    linarith
  have hAg2 : 4 * (e₀ * 4 + 18 + aρ + 3) ≤ Ag := by
    have : 0 ≤ 4 * (e₀ * (k : ℝ) + 1 + 3) := by positivity
    linarith
  have hm2 : mesh ≤ V ^ (-(2 : ℝ)) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by
      have : 0 ≤ e₀ * (k : ℝ) := by positivity
      linarith))
  have hV2' : V ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hm1 : mesh ≤ 1 := hm2.trans hV2'
  have h512 : mesh ^ (5 / 12 : ℝ) ≤ mesh ^ (1 / 4 : ℝ) := by
    rcases eq_or_lt_of_le hmesh0 with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge h0 hm1 (by norm_num)
  have h140 : 0 ≤ mesh ^ (1 / 4 : ℝ) := Real.rpow_nonneg hmesh0 _
  have hSk : ∀ j : ℕ, rowExpStep_S Cd A DS V ^ j = (Cd + 18) ^ j * V ^ (e₀ * j) := by
    intro j
    rw [rowExpStep_S, mul_pow, ← he₀, Real.rpow_mul hV0.le, Real.rpow_natCast]
  have h1 := rs_mesh hV1 hV2 hmesh0 hmesh hAg1
  have h2 := rs_mesh hV1 hV3 hmesh0 hmesh hAg2
  have hSk0 : 0 ≤ c * rowExpStep_S Cd A DS V ^ k := by
    rw [hSk]
    have := Real.rpow_nonneg hV0.le (e₀ * k)
    positivity
  have e1 : C₁ * V ^ (e₀ * k + 1) = 6 * V * (c * rowExpStep_S Cd A DS V ^ k) := by
    rw [hSk, Real.rpow_add_one hV0.ne', hC₁]
    ring
  rw [e1] at h1
  refine ⟨hm2, ?_, ?_, ?_⟩
  · have hS4 := hSk 4
    have hrad : rowExpStep_rad Cd A DS V (V ^ (-aρ)) = 2 * (C₂ * V ^ (e₀ * 4 + 18 + aρ))⁻¹ := by
      rw [rowExpStep_rad, hS4, Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_neg hV0.le,
        Real.rpow_neg hV0.le, hC₂]
      push_cast
      field_simp
    have hpos : 0 < C₂ * V ^ (e₀ * 4 + 18 + aρ) := mul_pos hC₂0 (Real.rpow_pos_of_pos hV0 _)
    rw [hrad]
    have h3 : mesh ^ (1 / 4 : ℝ) < (C₂ * V ^ (e₀ * 4 + 18 + aρ))⁻¹ := by
      have h4 : V ^ (-(2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
      rw [← one_div, lt_div_iff₀ hpos, mul_comm]
      exact h2.trans_lt h4
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ h140) h1
    refine mul_le_mul_of_nonneg_right ?_ hSk0
    linarith
  · calc c * rowExpStep_S Cd A DS V ^ k * (2 * mesh ^ (5 / 12 : ℝ))
        ≤ c * rowExpStep_S Cd A DS V ^ k * (6 * V * mesh ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hSk0
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 6 * V by linarith) h140
          linarith
      _ = 6 * V * (c * rowExpStep_S Cd A DS V ^ k) * mesh ^ (1 / 4 : ℝ) := by ring
      _ ≤ _ := h1

end Anderson2D.Stage
