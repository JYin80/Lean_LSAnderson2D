module

public import Anderson2D.Stage.PassDiagCaps

/-!
# The passive observable at a node of a stage

The bounds of the observable `log(p_{ω,x} + .01)` of §14.2 at a state with a positive root, a
gapped response, the polynomial size and a provisional bound of the passive diagonals, and the
node condition of the stop of the passive tests.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The state of a node -/

/-- The hypotheses of the one-step expansion and of the drift and noise bounds of §14.2 at the
state `p = (Z, s)` and the root `ν₀`: a gapped positive root with the field cap `V`, the size
`M^a`, a small `J₀/𝔪 ≤ η` and the provisional bound `p_{ω,x} ≤ P` at every width. -/
structure PassDiagNode_Pt (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y ρ V M a P η : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) : Prop where
  realSym : RealSym H0
  γ_pos : 0 < γ
  Y_pos : 0 < Y
  one_lt : 1 < M
  side_le : (l : ℝ) ^ 2 ≤ V
  beta_le : (remVar γ p.2)⁻¹ ≤ V
  root : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀
  inv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3)
  cap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)
  size : PolySize (baseData H0 E γ Y p ν₀) M a
  small : (baseData H0 E γ Y p ν₀).J 0 ≤ η * (baseData H0 E γ Y p ν₀).m
  η_le : η ≤ 1
  one_le : 1 ≤ P
  passive : PassiveDiagLine (baseData H0 E γ Y p ν₀) P

/-- The error of the drift of `log(p_{ω,x} + .01)` at a node: `L√η + √(ηP) + η + P³η^{1/15}`,
`L = 1 + log M`. -/
def passDiagNode_err (M P η : ℝ) : ℝ :=
  (1 + Real.log M) * Real.sqrt η + Real.sqrt (η * P) + η + P ^ 3 * η ^ (1 / 15 : ℝ)

/-- The masses of the base data at a positive root are positive. -/
theorem passDiagNode_mass_pos {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hγ : 0 < γ)
    (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (hr : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀) (x : Site l) :
    0 < (baseData H0 E γ Y p ν₀).h ∧ 0 < (baseData H0 E γ Y p ν₀).y x ∧
      0 < (baseData H0 E γ Y p ν₀).mass x := by
  have hy : 0 < (baseData H0 E γ Y p ν₀).y x := by
    change 0 < (ν₀ x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hr.2.2 x) hY
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hh : 0 < (baseData H0 E γ Y p ν₀).h :=
    div_pos (mul_pos (pow_pos hY 2) hβ) (one_div_pos.2 (mul_pos hγ hY))
  exact ⟨hh, hy, mul_pos hh (pow_pos hy 2)⟩

/-- The drift, the noise and the value of `log(p_{ω,x} + .01)` at a node (§14.2). -/
theorem passDiagNode_bounds (a : ℝ) (ha : 0 < a) : ∃ Cst : ℝ, 0 < Cst ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y ρ V M P η v Pv : ℝ)
      (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), PassDiagNode_Pt H0 E γ Y ρ V M a P η p ν₀ →
      0 ≤ v → Pv ≤ P →
      (∀ z, (passiveN (baseData H0 E γ Y p ν₀).C (wideLam (baseData H0 E γ Y p ν₀) v) z z).re /
        ((baseData H0 E γ Y p ν₀).m * (baseData H0 E γ Y p ν₀).mass z) ≤ Pv) →
      ∀ x : Site l,
        let d := baseData H0 E γ Y p ν₀
        let lam := wideLam d v
        let X := fun q => baseObsFn H0 E γ Y ρ (passDiagCaps_obs v) ν₀ q x x
        (gen γ X p).re ≤ (lam - 1) / lam * Real.sqrt (Pv / lam) + Cst * passDiagNode_err M P η ∧
          ∑ j, ‖noiseCoef γ X p j‖ ^ 2 ≤ Cst * (P ^ 3 * η ^ (1 / 15 : ℝ) + η) ∧
          X p = ((Real.log ((passiveN d.C lam x x).re / (d.m * d.mass x) + 0.01) : ℝ) : ℂ) := by
  obtain ⟨Cst, hCst, hB⟩ := passDiagCaps_obs_bounds (4 / 3) a (by norm_num) ha
  obtain ⟨Cd, A, -, -, hbr⟩ := stb_branch_ex
  refine ⟨Cst, hCst, ?_⟩
  intro l _ H0 E γ Y ρ V M P η v Pv p ν₀ h hv hPvP hPv x d lam X
  obtain ⟨hbranch, hpU, hνp, -, -, -⟩ := hbr l H0 E γ V ρ p ν₀ h.realSym h.γ_pos h.side_le
    h.beta_le h.root h.inv h.cap h.ρ_pos h.ρ_le
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0 with hν
  have ed : baseBranch H0 E γ Y ν p = d := by
    change baseData H0 E γ Y p (ν p) = _
    rw [hνp]
  have hmass := passDiagNode_mass_pos h.γ_pos h.Y_pos (Y := Y) h.root
  obtain ⟨-, -, eQ, -⟩ := passDiagCaps_base_eq H0 E γ h.Y_pos p ν₀
  have hinv : InvBound d (4 / 3) := by
    have h1 := (invBound_iff_opNormLe (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3)
      (div_pos (mul_pos h.γ_pos (Real.exp_pos _)) (one_div_pos.2 h.γ_pos))
      (fun z => h.root.2.2 z)).1 h.inv
    refine (invBound_iff_opNormLe d (4 / 3) (hmass x).1 fun z => (hmass z).2.1).2 ?_
    rw [show analyticQ d.G d.β = _ from eQ]
    exact h1
  have hm0 : 0 < d.m := one_div_pos.2 (mul_pos h.γ_pos h.Y_pos)
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hmass b).2.2.le (by simp)) (sq_nonneg _)
  have hε0 : 0 ≤ d.J 0 / d.m := div_nonneg hJ0 hm0.le
  have hεη : d.J 0 / d.m ≤ η := (div_le_iff₀ hm0).2 h.small
  have hη0 : 0 ≤ η := hε0.trans hεη
  have hP0 : 0 ≤ P := zero_le_one.trans h.one_le
  have hL : 0 ≤ 1 + Real.log M := by
    have := Real.log_nonneg h.one_lt.le
    linarith
  have hb := hB l H0 E γ Y M v Pv P ν _ p h.realSym h.γ_pos h.Y_pos h.one_lt hbranch hpU hv
    (by rw [ed]; exact hinv) (by rw [ed]; exact h.size)
    (by
      rw [ed]
      have := h.small
      have h1 : η * d.m ≤ 1 * d.m := mul_le_mul_of_nonneg_right h.η_le hm0.le
      rw [one_mul] at h1
      exact this.trans h1) h.one_le
    (by rw [ed]; exact h.passive) (by rw [ed]; exact hPv) x
  simp only [ed] at hb
  obtain ⟨h1, h2, h3⟩ := hb
  have e15 : (d.J 0 / d.m) ^ (1 / 15 : ℝ) ≤ η ^ (1 / 15 : ℝ) :=
    Real.rpow_le_rpow hε0 hεη (by norm_num)
  have eX : X p = passDiagCaps_obs v d x x := by
    change passDiagCaps_obs v (baseBranch H0 E γ Y ν p) x x = _
    rw [ed]
  refine ⟨h1.trans ?_, h2.trans ?_, eX.trans h3⟩
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hCst.le)
    unfold passDiagNode_err
    have e1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hεη) hL
    have e2 : Real.sqrt (d.J 0 / d.m * Pv) ≤ Real.sqrt (η * P) := by
      refine Real.sqrt_le_sqrt ?_
      calc d.J 0 / d.m * Pv ≤ d.J 0 / d.m * P := mul_le_mul_of_nonneg_left hPvP hε0
        _ ≤ η * P := mul_le_mul_of_nonneg_right hεη hP0
    have e3 := mul_le_mul_of_nonneg_left e15 (pow_nonneg hP0 3)
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ hCst.le
    have e3 := mul_le_mul_of_nonneg_left e15 (pow_nonneg hP0 3)
    linarith

/-- The step ball of a node has radius at most `1`. -/
private theorem pn_ball {V ρ : ℝ} (hV : 1 ≤ V) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)) :
    1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 ∧ ρ ≤ V⁻¹ := by
  have hV0 : 0 < V := by linarith
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV (by norm_num)
  have hV18' : 0 ≤ V ^ (-18 : ℝ) := Real.rpow_nonneg hV0.le _
  have hρ1 : ρ ≤ 1 / 1000 := by
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρ
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  constructor
  · calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
          gcongr
          linarith
      _ ≤ 1 / 2 := by norm_num
  · have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρ
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1

/-- The data along a branch at one point depend on the value of the branch there only. -/
private theorem pn_branch_const (H0 : Matrix (Site l) (Site l) ℂ) (N E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    branchData' H0 N E γ (fun _ => ν q) q = branchData' H0 N E γ ν q := by
  simp only [branchData']

/-- The entries of the observable along the continuation step of a node have caps
`10³⁶((C_d + 16)V^{A+2})^{64}` on the step ball. -/
theorem passDiagNode_cap {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A) (hbr : stepTestBound_Branch Cd A)
    {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y ρ V M a P η v : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (h : PassDiagNode_Pt H0 E γ Y ρ V M a P η p ν₀) (hv : 0 ≤ v)
    (hvV : v / Y ^ 2 ≤ V) (a' b' : Site l) :
    IsOpen (stepTestBound_U V ρ p) ∧ p ∈ stepTestBound_U V ρ p ∧
      branchStep_cap (stepTestBound_U V ρ p)
        (fun q => baseObsFn H0 E γ Y ρ (passDiagCaps_obs v) ν₀ q a' b')
        (10 ^ 36 * ((Cd + 16) * V ^ (A + 2)) ^ 64) := by
  obtain ⟨hbranch, hpU, -, hstep, -, hder⟩ := hbr l H0 E γ V ρ p ν₀ h.realSym h.γ_pos h.side_le
    h.beta_le h.root h.inv h.cap h.ρ_pos h.ρ_le
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans h.side_le
  obtain ⟨hball, hρV⟩ := pn_ball hV1 h.ρ_pos h.ρ_le
  have hds : ∀ q ∈ stepTestBound_U V ρ p, ‖q.1 - p.1‖ < 1 / 2 ∧ |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    have h4 := norm_nonneg (q.1 - p.1)
    have h5 := abs_nonneg (q.2 - p.2)
    constructor <;> linarith
  obtain ⟨hP, -⟩ := be_prim h.realSym h.γ_pos h.side_le h.beta_le h.root h.cap hρV hCd hA hbranch
    (fun q hq => (hds q hq).2) (fun q hq => (hstep q hq).2) hder
  refine ⟨hbranch.1, hpU, ?_⟩
  have hc := passDiagCaps_cap_obs hP h.realSym (by rw [stb_card]; exact h.side_le) (N := 1 / γ)
    (div_nonneg hv (sq_nonneg Y)) hvV (fun q hq => ((hds q hq).1.trans (by norm_num)).le) a' b'
  have e : ∀ q ∈ stepTestBound_U V ρ p, baseObsFn H0 E γ Y ρ (passDiagCaps_obs v) ν₀ q a' b' =
      passDiagCaps_obs (v / Y ^ 2) (branchData' H0 (1 / γ) E γ
        (fun q => (baseStep H0 E γ ρ q ν₀).getD 0) q) a' b' := fun q hq => by
    have h1 := passDiagCaps_obs_scale h.realSym h.γ_pos (1 / γ) h.Y_pos q
      ((baseStep H0 E γ ρ q ν₀).getD 0) hv (hbranch.2.2 q hq)
    change passDiagCaps_obs v (baseData H0 E γ Y q ((baseStep H0 E γ ρ q ν₀).getD 0)) a' b' = _
    rw [h1]
    exact congrArg (fun d => passDiagCaps_obs (v / Y ^ 2) d a' b')
      (pn_branch_const H0 (1 / γ) E γ (fun q => (baseStep H0 E γ ρ q ν₀).getD 0) q)
  refine ⟨hc.1, hc.2.1.congr e, fun q hq j hj => ?_⟩
  have heq : (fun q => baseObsFn H0 E γ Y ρ (passDiagCaps_obs v) ν₀ q a' b') =ᶠ[nhds q] _ :=
    Filter.eventually_of_mem (hbranch.1.mem_nhds hq) e
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hc.2.2 q hq j hj

/-! ### The response at a root state -/

/-- At a root state `C = (R − i)⁻¹` with `R` Hermitian, `Kc_x > 0` and `p_{1,x} = 1` (§14.2). -/
theorem passDiagNode_rootState (d : RespData l) (hd : RootState d) :
    ∃ R : Matrix (Site l) (Site l) ℂ, R.IsHermitian ∧
      d.C = (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ ∧
      (∀ x, 0 < d.m * d.mass x) ∧ ∀ x, (passiveN d.C 1 x x).re = d.m * d.mass x := by
  have hmass := (field_markov d hd).2.2.2.2.1
  obtain ⟨hβ, hm, H, E, hH, hroot, hG⟩ := hd
  obtain ⟨R, hR, hC, -⟩ := passDiagStep_lorentz hH.1 hβ hroot hG
  refine ⟨R, hR, hC, fun x => mul_pos hm (hmass x), fun x => ?_⟩
  have h1 := (passDiagStep_passive H E 0 d hH.1 hβ hm hroot hG le_rfl).2 x
  have hGdet : IsUnit d.G.det := by rw [hG]; exact isUnit_nonsing_inv_det _ hroot.1
  have e0 : wideLam d 0 = 1 := by simp [wideLam]
  have hy : 0 < d.y x := hroot.2.2 x
  have e1 : (d.G x x).im = d.y x := by
    rw [hG, ← hroot.2.1 x]
    rfl
  rw [e0, passDiagCaps_wideG_zero d hGdet, e1, div_self hy.ne'] at h1
  exact (div_eq_one_iff_eq (mul_pos hm (hmass x)).ne').1 h1

/-- Scaling a matrix by a nonzero real scales its inverse by the reciprocal. -/
private theorem pn_inv_smul {Y : ℝ} (hY : Y ≠ 0) (A : Matrix (Site l) (Site l) ℂ) :
    ((Y : ℂ) • A)⁻¹ = ((Y⁻¹ : ℝ) : ℂ) • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · have : Invertible (Y : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.2 hY)
    rw [Matrix.inv_smul A _ hA, invOf_eq_inv]
    push_cast
    rfl
  · have h : ¬ IsUnit ((Y : ℂ) • A).det := by
      rw [Matrix.det_smul]
      exact fun h => hA (isUnit_of_mul_isUnit_right h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

omit [NeZero l] in
/-- The pencil of `(Y H, Y E, Y²β, ν/Y)` is `Y` times the pencil of `(H, E, β, ν)`. -/
private theorem pn_pencil_scale (A : Matrix (Site l) (Site l) ℂ) (E β Y : ℝ) (ν : Site l → ℂ)
    (hY : Y ≠ 0) :
    fieldPencil ((Y : ℂ) • A) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil A E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      diagonal_apply_eq, smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- The base data (11.1) of a positive root of a real symmetric base is a root state. -/
theorem passDiagNode_baseRoot {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
    (h : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) :
    RootState (baseData H0 E γ Y p ν) := by
  have hb : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hY0 : Y ≠ 0 := hY.ne'
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
  have hscale := pn_pencil_scale (respHam' H0 p.1) E (remVar γ p.2) Y ν hY0
  have hr := passDiagCaps_realSym hH p.1
  refine ⟨by change 0 < Y ^ 2 * remVar γ p.2; positivity,
    by change 0 < 1 / (γ * Y); positivity, (Y : ℂ) • respHam' H0 p.1, Y * E, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · refine Matrix.IsHermitian.ext fun x z => ?_
    have := hr.1.apply x z
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, this]
  · intro x z
    rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hr.2 x z, mul_zero]
  · change IsUnit (fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
      (fun x => ν x / (Y : ℂ))).det
    rw [hscale, Matrix.det_smul]
    exact IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hY')) h.1
  · intro x
    change ν x / (Y : ℂ) = (fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
      (fun x => ν x / (Y : ℂ)))⁻¹ x x
    rw [hscale, pn_inv_smul hY0, Matrix.smul_apply, smul_eq_mul, ← h.2.1 x]
    push_cast
    field_simp
  · intro x
    change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (h.2.2 x) hY
  · change ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹ =
      (fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
        (fun x => ν x / (Y : ℂ)))⁻¹
    rw [hscale, pn_inv_smul hY0]

/-- The passive diagonals at every width `ω ≥ 1` from the integer widths, with the
interpolation cost two of §14.2. -/
theorem passDiagNode_line_of_nat (d : RespData l) (hd : RootState d) {P : ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → ∀ x, (passiveN d.C k x x).re / (d.m * d.mass x) ≤ P) :
    PassiveDiagLine d (2 * P) := by
  obtain ⟨R, hR, hC, ha, -⟩ := passDiagNode_rootState d hd
  intro w hw x
  have hk : 1 ≤ ⌊w⌋₊ := (Nat.one_le_floor_iff w).2 hw
  have h1 : ((⌊w⌋₊ : ℕ) : ℝ) ≤ w := Nat.floor_le (by linarith)
  have h2 : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
  have hk' : (1 : ℝ) ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast hk
  have h3 := passDiagBase_interp R hR d.C hC (by linarith) h1 (by linarith) x
  have h4 := (div_le_iff₀ (ha x)).1 (h _ hk x)
  rw [div_le_iff₀ (ha x)]
  linarith

end Anderson2D.Stage
