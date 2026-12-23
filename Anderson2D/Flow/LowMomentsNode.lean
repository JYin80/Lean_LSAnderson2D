module

public import Anderson2D.Flow.StopRun
public import Anderson2D.Flow.GridStep
public import Anderson2D.Flow.DerivCaps
public import Anderson2D.Flow.RowDrift
public import Anderson2D.Flow.Compactness
public import Anderson2D.Flow.RootJoint
public import Anderson2D.Flow.BaseContinuation
public import Anderson2D.SiteTest.Closure
public import Anderson2D.Grid.Taylor
public import Anderson2D.Grid.Frozen

/-!
# The node layer of the low moments

The time-dependent generator and bracket, the rows normalized by the ceilings (9.5), their
drifts and brackets at a guarded state from (9.8), and one grid step of a normalized row along
the run (§9.1.4).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

section NodeDefs

variable {l : ℕ} [NeZero l]

/-- The generator `∂_s + (β_s/2)Δ_Z` of `dZ = √β_s dW` applied to a time-dependent functional
`F(s, Z)` at `(Z, s)`, `β_s = γe^{−s}`. -/
def genT (γ : ℝ) (F : ℝ → (Site l → ℝ) → ℝ) (Z : Site l → ℝ) (s : ℝ) : ℝ :=
  deriv (fun t => F t Z) s + remVar γ s / 2 * laplacianAt (F s) Z

/-- The bracket rate `β_s|∇_Z F(s, ·)|²` at `(Z, s)`. -/
def bracketT (γ : ℝ) (F : ℝ → (Site l → ℝ) → ℝ) (Z : Site l → ℝ) (s : ℝ) : ℝ :=
  remVar γ s * ∑ x, (fderiv ℝ (F s) Z (Pi.single x 1)) ^ 2

/-- The normalized row `X_{j,a}(s, Z) = F_{j,a}/H_j(s)` of §9.1.4 for the base
`H₀ + diag Z`, with the ceiling `H_j(s) = H_j° + H_j⁺e^{−(s−i)/100}` of (9.5). -/
def rowX (H0 : Matrix (Site l) (Site l) ℂ) (E γ Hc Hp i : ℝ) (j : ℕ) (a : Site l) (s : ℝ)
    (Z : Site l → ℝ) : ℝ :=
  rowF (stateData' H0 E γ (Z, s)) j a / ceilH Hc Hp i s

end NodeDefs

section Ceil

/-- The ceiling is at least `H°`. -/
private theorem ln_ceil_ge {Hc Hp : ℝ} (hHp : 0 ≤ Hp) (i s : ℝ) : Hc ≤ ceilH Hc Hp i s := by
  unfold ceilH
  have := Real.exp_pos (-(s - i) / 100)
  nlinarith

/-- The ceiling is positive. -/
private theorem ln_ceil_pos {Hc Hp : ℝ} (hHc : 0 < Hc) (hHp : 0 ≤ Hp) (i s : ℝ) :
    0 < ceilH Hc Hp i s :=
  hHc.trans_le (ln_ceil_ge hHp i s)

/-- `H⁺e^{−(s−i)/100} ≤ H(s)`. -/
private theorem ln_exp_le_ceil {Hc Hp : ℝ} (hHc : 0 < Hc) (i s : ℝ) :
    Hp * Real.exp (-(s - i) / 100) ≤ ceilH Hc Hp i s := by
  unfold ceilH
  linarith

/-- The derivative of the ceiling. -/
private theorem ln_ceil_deriv (Hc Hp i s : ℝ) :
    HasDerivAt (fun t => ceilH Hc Hp i t) (-(Hp * Real.exp (-(s - i) / 100)) / 100) s := by
  have h : HasDerivAt (fun t : ℝ => -(t - i) / 100) (-1 / 100) s := by
    have := ((hasDerivAt_id s).sub_const i).neg.div_const 100
    simpa using this
  have h2 := (h.exp.const_mul Hp).const_add Hc
  unfold ceilH
  convert h2 using 1
  ring

/-- The derivative of `1/H`: `g′ = H⁺e^{−(s−i)/100}/(100H²)`. -/
private theorem ln_inv_deriv {Hc Hp : ℝ} (hHc : 0 < Hc) (hHp : 0 ≤ Hp) (i s : ℝ) :
    HasDerivAt (fun t => (ceilH Hc Hp i t)⁻¹)
      (Hp * Real.exp (-(s - i) / 100) / (100 * ceilH Hc Hp i s ^ 2)) s := by
  have h := (ln_ceil_deriv Hc Hp i s).inv (ln_ceil_pos hHc hHp i s).ne'
  convert h using 1
  field_simp

/-- The second derivative of `1/H`. -/
private theorem ln_inv_deriv2 {Hc Hp : ℝ} (hHc : 0 < Hc) (hHp : 0 ≤ Hp) (i s : ℝ) :
    HasDerivAt (fun t => Hp * Real.exp (-(t - i) / 100) / (100 * ceilH Hc Hp i t ^ 2))
      (Hp * Real.exp (-(s - i) / 100) / (10 ^ 4 * ceilH Hc Hp i s ^ 2) *
        (2 * (Hp * Real.exp (-(s - i) / 100)) / ceilH Hc Hp i s - 1)) s := by
  have hH := ln_ceil_pos hHc hHp i s
  have h : HasDerivAt (fun t : ℝ => -(t - i) / 100) (-1 / 100) s := by
    have := ((hasDerivAt_id s).sub_const i).neg.div_const 100
    simpa using this
  have hn := h.exp.const_mul Hp
  have hd := ((ln_ceil_deriv Hc Hp i s).fun_pow 2).const_mul 100
  have hq := hn.div hd (by positivity)
  convert hq using 1
  field_simp
  ring

/-- `0 ≤ g′ ≤ 1/(100H°)`. -/
private theorem ln_inv_deriv_le {Hc Hp : ℝ} (hHc : 0 < Hc) (hHp : 0 ≤ Hp) (i s : ℝ) :
    0 ≤ Hp * Real.exp (-(s - i) / 100) / (100 * ceilH Hc Hp i s ^ 2) ∧
      Hp * Real.exp (-(s - i) / 100) / (100 * ceilH Hc Hp i s ^ 2) ≤ 1 / (100 * Hc) := by
  have hH := ln_ceil_pos hHc hHp i s
  have hge := ln_ceil_ge (Hc := Hc) hHp i s
  have he := ln_exp_le_ceil (Hp := Hp) hHc i s
  have he0 : 0 ≤ Hp * Real.exp (-(s - i) / 100) := mul_nonneg hHp (Real.exp_pos _).le
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul he hge hHc.le hH.le]

/-- `|g″| ≤ 1/(10⁴H°)`. -/
private theorem ln_inv_deriv2_le {Hc Hp : ℝ} (hHc : 0 < Hc) (hHp : 0 ≤ Hp) (i s : ℝ) :
    |Hp * Real.exp (-(s - i) / 100) / (10 ^ 4 * ceilH Hc Hp i s ^ 2) *
        (2 * (Hp * Real.exp (-(s - i) / 100)) / ceilH Hc Hp i s - 1)| ≤ 1 / (10 ^ 4 * Hc) := by
  have hH := ln_ceil_pos hHc hHp i s
  have hge := ln_ceil_ge (Hc := Hc) hHp i s
  have he := ln_exp_le_ceil (Hp := Hp) hHc i s
  set e := Hp * Real.exp (-(s - i) / 100) with hedef
  have he0 : 0 ≤ e := mul_nonneg hHp (Real.exp_pos _).le
  set H := ceilH Hc Hp i s
  have h1 : |2 * e / H - 1| ≤ 1 := by
    rw [abs_le]
    constructor
    · have : 0 ≤ 2 * e / H := by positivity
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hH]
      linarith
  have h2 : e / (10 ^ 4 * H ^ 2) ≤ 1 / (10 ^ 4 * Hc) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul he hge hHc.le hH.le]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e / (10 ^ 4 * H ^ 2))]
  calc e / (10 ^ 4 * H ^ 2) * |2 * e / H - 1| ≤ e / (10 ^ 4 * H ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 1 / (10 ^ 4 * Hc) := by rw [mul_one]; exact h2

/-- `|1/H(t′) − 1/H(t)| ≤ (t′ − t)/(100H°)` for `t ≤ t′`. -/
private theorem ln_inv_incr {Hc Hp : ℝ} (hHc : 0 < Hc) (hHp : 0 ≤ Hp) (i : ℝ) {t t' : ℝ}
    (htt : t ≤ t') :
    |(ceilH Hc Hp i t')⁻¹ - (ceilH Hc Hp i t)⁻¹| ≤ (t' - t) / (100 * Hc) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u => (ceilH Hc Hp i u)⁻¹)
    (fun u _ => (ln_inv_deriv hHc hHp i u).hasDerivWithinAt)
    (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ln_inv_deriv_le hHc hHp i u).1]
      exact (ln_inv_deriv_le hHc hHp i u).2) t' (Set.right_mem_Icc.2 htt)
  rw [Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  ring

/-- The Taylor error of `1/H`: `|g(t′) − g(t) − (t′ − t)g′(t)| ≤ (t′ − t)²/(10⁴H°)`. -/
private theorem ln_inv_taylor {Hc Hp : ℝ} (hHc : 0 < Hc) (hHp : 0 ≤ Hp) (i : ℝ) {t t' : ℝ}
    (htt : t ≤ t') :
    |(ceilH Hc Hp i t')⁻¹ - (ceilH Hc Hp i t)⁻¹ -
        (t' - t) * (Hp * Real.exp (-(t - i) / 100) / (100 * ceilH Hc Hp i t ^ 2))| ≤
      (t' - t) ^ 2 / (10 ^ 4 * Hc) := by
  set g' : ℝ → ℝ := fun u => Hp * Real.exp (-(u - i) / 100) / (100 * ceilH Hc Hp i u ^ 2)
  have hg'm : ∀ u ∈ Set.Icc t t', |g' u - g' t| ≤ (t' - t) / (10 ^ 4 * Hc) := by
    intro u hu
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := g')
      (fun w _ => (ln_inv_deriv2 hHc hHp i w).hasDerivWithinAt)
      (fun w _ => by rw [Real.norm_eq_abs]; exact ln_inv_deriv2_le hHc hHp i w) u hu
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [div_eq_mul_one_div (t' - t), mul_comm (t' - t)]
    exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u => (ceilH Hc Hp i u)⁻¹ - u * g' t) (f' := fun u => g' u - g' t)
    (fun u _ => ((ln_inv_deriv hHc hHp i u).sub ((hasDerivAt_id u).mul_const (g' t))).congr_deriv
      (by simp [g']) |>.hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact hg'm u (Set.Ico_subset_Icc_self hu))
    t' (Set.right_mem_Icc.2 htt)
  rw [Real.norm_eq_abs] at h
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · congr 1
    ring
  · ring

end Ceil

section Scale

variable {ι : Type*} [Fintype ι]

/-- Iterated derivatives of `f/c` are those of `f` divided by `c`. -/
private theorem ln_iter_div {f : (ι → ℝ) → ℝ} {Z : ι → ℝ} {i : ℕ} (hf : ContDiffAt ℝ i f Z)
    (c : ℝ) : iteratedFDeriv ℝ i (fun z => f z / c) Z = c⁻¹ • iteratedFDeriv ℝ i f Z := by
  have e : (fun z => f z / c) = fun z => c⁻¹ • f z := funext fun z => by
    rw [smul_eq_mul, div_eq_inv_mul]
  rw [e, iteratedFDeriv_const_smul_apply' hf]

/-- `‖Dⁱ(f/c)‖ = ‖Dⁱf‖/|c|`. -/
private theorem ln_norm_iter_div {f : (ι → ℝ) → ℝ} {Z : ι → ℝ} {i : ℕ} (hf : ContDiffAt ℝ i f Z)
    {c : ℝ} (hc : 0 < c) :
    ‖iteratedFDeriv ℝ i (fun z => f z / c) Z‖ = ‖iteratedFDeriv ℝ i f Z‖ / c := by
  rw [ln_iter_div hf, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, inv_mul_eq_div]

/-- The Laplacian of `f/c` is that of `f` divided by `c`. -/
private theorem ln_lap_div {f : (ι → ℝ) → ℝ} {Z : ι → ℝ} (hf : ContDiffAt ℝ 2 f Z) (c : ℝ) :
    laplacianAt (fun z => f z / c) Z = laplacianAt f Z / c := by
  unfold laplacianAt
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ln_iter_div hf]
  exact (div_eq_inv_mul _ _).symm

/-- The derivative of `f/c` is that of `f` divided by `c`. -/
private theorem ln_fderiv_div {f : (ι → ℝ) → ℝ} {Z : ι → ℝ} (hf : DifferentiableAt ℝ f Z)
    (c : ℝ) (v : ι → ℝ) : fderiv ℝ (fun z => f z / c) Z v = fderiv ℝ f Z v / c := by
  have h := hf.hasFDerivAt.const_mul c⁻¹
  have e : (fun z => f z / c) = fun z => c⁻¹ * f z := funext fun z => by rw [div_eq_inv_mul]
  rw [e, h.fderiv]
  exact (div_eq_inv_mul _ _).symm

end Scale

/-- Normalization by the ceiling (9.5) (§9.1.4): for `F/H` with
`H(s) = H° + H⁺e^{−(s−i)/100}`, `H° > 0`, `H⁺ ≥ 0`, the generator is `genF/H + r·F/H` and the
bracket is `bracketF/H²`, with rate `r = −H′/H ∈ [0, 1/100]`. -/
theorem lowNode_normalize {l : ℕ} [NeZero l] (γ Hc Hp i : ℝ) (hHc : 0 < Hc) (hHp : 0 ≤ Hp)
    (F : ℝ → (Site l → ℝ) → ℝ) (Z : Site l → ℝ) (s : ℝ)
    (hFt : DifferentiableAt ℝ (fun t => F t Z) s) (hFz : ContDiffAt ℝ 2 (F s) Z) :
    genT γ (fun t Z' => F t Z' / ceilH Hc Hp i t) Z s =
        genT γ F Z s / ceilH Hc Hp i s +
          Hp * Real.exp (-(s - i) / 100) / (100 * ceilH Hc Hp i s) * (F s Z / ceilH Hc Hp i s) ∧
      bracketT γ (fun t Z' => F t Z' / ceilH Hc Hp i t) Z s =
        bracketT γ F Z s / ceilH Hc Hp i s ^ 2 ∧
      0 ≤ Hp * Real.exp (-(s - i) / 100) / (100 * ceilH Hc Hp i s) ∧
      Hp * Real.exp (-(s - i) / 100) / (100 * ceilH Hc Hp i s) ≤ 1 / 100 := by
  have hH := ln_ceil_pos hHc hHp i s
  have he := ln_exp_le_ceil (Hp := Hp) hHc i s
  have he0 : 0 ≤ Hp * Real.exp (-(s - i) / 100) := mul_nonneg hHp (Real.exp_pos _).le
  have hd : HasDerivAt (fun t => F t Z / ceilH Hc Hp i t)
      (deriv (fun t => F t Z) s * (ceilH Hc Hp i s)⁻¹ +
        F s Z * (Hp * Real.exp (-(s - i) / 100) / (100 * ceilH Hc Hp i s ^ 2))) s := by
    have h := hFt.hasDerivAt.fun_mul (ln_inv_deriv hHc hHp i s)
    have e : (fun t => F t Z / ceilH Hc Hp i t) = fun t => F t Z * (ceilH Hc Hp i t)⁻¹ :=
      funext fun t => div_eq_mul_inv _ _
    rw [e]
    exact h
  refine ⟨?_, ?_, by positivity, ?_⟩
  · unfold genT
    rw [hd.deriv, ln_lap_div hFz]
    field_simp
    ring
  · unfold bracketT
    simp only [ln_fderiv_div (hFz.differentiableAt (by norm_num))]
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [div_pow]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

section State

variable {l : ℕ} [NeZero l]

open Filter Topology

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem ln_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem ln_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- At a state of the root domain: `𝔪 > 0`, `c > 0`, `D` symmetric and nonnegative with
`∑_b c_b D_ab = 1`. -/
private theorem ln_state {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    0 < (stateData' H0 E γ p).m ∧
      (∀ a, 0 < (stateData' H0 E γ p).mass a) ∧
      (∀ a b, (stateData' H0 E γ p).D a b = (stateData' H0 E γ p).D b a) ∧
      (∀ a b, 0 ≤ (stateData' H0 E γ p).D a b) ∧
      (∀ a, ∑ b, (stateData' H0 E γ p).mass b * (stateData' H0 E γ p).D a b = 1) := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq' hH hν hγ).2
  have hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) :=
    he ▸ hν.1
  have hgap : AnalyticGap (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) q := by
    unfold stateG'
    rw [he]
    exact hν.2.2.2
  have hm : 0 < (stateData' H0 E γ p).m := one_div_pos.mpr hγ
  have hβ : 0 < (stateData' H0 E γ p).β := mul_pos hγ (Real.exp_pos _)
  obtain ⟨hsym, -, -, -, -, hsum, hms, -⟩ :=
    resp_markov (ln_herm hH p.1) (ln_real hH p.1) (stateData' H0 E γ p)
      hm hβ hroot rfl ⟨hν.2.1, hν.2.2.1⟩ hgap
  set d := stateData' H0 E γ p
  have hc : ∀ a, 0 < d.mass a := fun a => (hms a).1
  refine ⟨hm, hc, fun a b => ?_, fun a b => ?_, hsum⟩
  · have e : d.C b a = d.C a b := by
      have := congrFun (congrFun hsym a) b
      simpa [Matrix.transpose_apply] using this
    simp only [RespData.D, e]
    ring
  · exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hm (hc a)) (hc b)).le

/-- `‖w‖²` is `C²` where `w` is. -/
private theorem ln_normSq {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun p' => ‖f p'‖ ^ 2) p := by
  have h : (fun p' => ‖f p'‖ ^ 2) = fun p' => (f p').re ^ 2 + (f p').im ^ 2 :=
    funext fun p' => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h]
  exact ((Complex.reCLM.contDiff.contDiffAt.comp p hf).pow 2).add
    ((Complex.imCLM.contDiff.contDiffAt.comp p hf).pow 2)

/-- `√` is `C²` at a positive point. -/
private theorem ln_sqrtAt {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  refine h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => ?_)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- The row functional `F_{j,a}` is `C²` along the states at a state of the root domain. -/
private theorem ln_rowF_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (j : ℕ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => rowF (stateData' H0 E γ p') j a) p := by
  obtain ⟨hm, hc, -⟩ := ln_state hH hγ hp
  have hmass : ∀ x, ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').mass x) p := fun x =>
    (stateData_contDiff' hH hγ hp (Pi.single a 1) x a).2.2.1
  have hC : ∀ x, ContDiffAt ℝ 2 (fun p' => ‖(stateData' H0 E γ p').C x a‖ ^ 2) p := by
    intro x
    exact ln_normSq (stateData_contDiff' hH hγ hp (Pi.single a 1) x a).2.2.2.1
  have hh : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / (1 / γ)) := by
    simp only [remVar]
    fun_prop
  have hrho : ∀ x, ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').rho x a) p := fun x => by
    have hpos : 0 < remVar γ p.2 / (1 / γ) := div_pos (mul_pos hγ (Real.exp_pos _))
      (one_div_pos.mpr hγ)
    exact contDiffAt_const.mul ((ln_sqrtAt hpos).comp p hh.contDiffAt)
  have hD : ∀ x, ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').D x a) p := fun x =>
    (hC x).div ((contDiffAt_const.mul (hmass x)).mul (hmass a))
      (mul_pos (mul_pos hm (hc x)) (hc a)).ne'
  exact ContDiffAt.sum fun x _ => ((hmass x).mul ((hrho x).pow _)).mul ((hD x).pow 2)

/-- The time and potential slices of the row functional at a state of the root domain. -/
private theorem ln_rowF_slices {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ} (hp : (Z, s) ∈ rootDomain' H0 E γ) (j : ℕ)
    (a : Site l) :
    DifferentiableAt ℝ (fun t => fOf H0 E γ (fun d => rowF d j a) t Z) s ∧
      ContDiffAt ℝ 2 (fOf H0 E γ (fun d => rowF d j a) s) Z := by
  have hΨ := ln_rowF_smooth hH hγ hp j a
  have h1 := hΨ.comp s (f := fun t : ℝ => (Z, t)) (contDiffAt_const.prodMk contDiffAt_id)
  have h2 := hΨ.comp Z (f := fun Z' : Site l → ℝ => (Z', s))
    (contDiffAt_id.prodMk contDiffAt_const)
  exact ⟨h1.differentiableAt (by norm_num), h2⟩

/-- The row functional is nonnegative when the masses are. -/
private theorem ln_rowF_nonneg (d : RespData l) (hc : ∀ a, 0 < d.mass a) (j : ℕ) (a : Site l) :
    0 ≤ rowF d j a := by
  refine Finset.sum_nonneg fun x _ => ?_
  have h0 : 0 ≤ d.rho x a := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have := (hc x).le
  positivity

/-- The pairing of the row `0` against the cell sum of (9.7): `⟨f, Pf⟩_c ≤ F_{0,a}/24 + C_ε⁺`
for `f = D_{·a}`, from the first clause of (9.7) at `ε = 1/24`, mass one and disjoint cells. -/
private theorem ln_pair0 (d : RespData l) (G : Spatial.CellGrid l) (Cε : ℝ)
    (hc : ∀ a, 0 < d.mass a) (hD0 : ∀ a b, 0 ≤ d.D a b)
    (hsum : ∀ a, ∑ b, d.mass b * d.D a b = 1) (hDs : ∀ a b, d.D a b = d.D b a)
    (hcpt : ∀ f : Site l → ℝ, ∑ a, d.mass a * f a * ∑ b, d.P a b * f b ≤
      (1 / 24) * (∑ a, d.mass a * f a ^ 2) +
        Cε * ∑ I : Fin G.k₁ × Fin G.k₂, (∑ a ∈ cellSet G I, d.mass a * |f a|) ^ 2)
    (a : Site l) : rowPair d 0 a ≤ rowF d 0 a / 24 + max Cε 0 := by
  have h := hcpt fun x => d.D x a
  set T : Fin G.k₁ × Fin G.k₂ → ℝ := fun I => ∑ x ∈ cellSet G I, d.mass x * |d.D x a| with hT
  have hT0 : ∀ I, 0 ≤ T I := fun I =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (abs_nonneg _)
  have hTsum : ∑ I, T I = 1 := by
    have e := Finset.sum_fiberwise Finset.univ G.cell fun x => d.mass x * |d.D x a|
    simp only [hT, cellSet]
    rw [e]
    rw [← hsum a]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_of_nonneg (hD0 x a), hDs x a]
  have hT1 : ∀ I, T I ≤ 1 := fun I => by
    rw [← hTsum]
    exact Finset.single_le_sum (fun J _ => hT0 J) (Finset.mem_univ I)
  have hS0 : 0 ≤ ∑ I, T I ^ 2 := Finset.sum_nonneg fun I _ => sq_nonneg _
  have hS1 : ∑ I, T I ^ 2 ≤ 1 := by
    rw [← hTsum]
    exact Finset.sum_le_sum fun I _ => by nlinarith [hT0 I, hT1 I]
  have hCS : Cε * ∑ I, T I ^ 2 ≤ max Cε 0 := by
    have h1 : Cε * ∑ I, T I ^ 2 ≤ max Cε 0 * ∑ I, T I ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
    have h2 : max Cε 0 * ∑ I, T I ^ 2 ≤ max Cε 0 * 1 :=
      mul_le_mul_of_nonneg_left hS1 (le_max_right _ _)
    linarith
  have e1 : rowPair d 0 a = ∑ x, d.mass x * d.D x a * ∑ y, d.P x y * d.D y a := by
    simp [rowPair]
  have e2 : rowF d 0 a = ∑ x, d.mass x * d.D x a ^ 2 := by
    simp [rowF]
  rw [e1, e2]
  have e3 : (1 / 24 : ℝ) * ∑ x, d.mass x * d.D x a ^ 2 = (∑ x, d.mass x * d.D x a ^ 2) / 24 := by
    ring
  linarith

end State

/-- The normalized drift and bracket of the row `j = 0` (§9.1.4, from (9.8) with (9.7) at
`ε = 1/24`) with the compactness (9.7) at one accuracy `w₀`: only the first clause of (9.7) is
used. -/
theorem lowNode_drift0' (q J KV K40 : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J)
    (K60 κm κp : ℝ) (hκ : 0 < κm ∧ κm ≤ κp) (k : ℕ) (δ lamOp : ℝ) (hk : 600 ≤ k) (hδ : 0 < δ)
    (hl0 : 0 < lamOp) (hl1 : lamOp ≤ 1) :
    ∃ Amin₀ : ℝ, ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ Ac : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ (Cε w₀ Rs : ℝ) (Hc Hp i : ℝ), 192 * max Cε 0 ≤ Hc → 0 < Hc →
      0 ≤ Hp → ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (G : Spatial.CellGrid l) (a : Site l),
      RealSym H0 → 0 < γ → γ ≤ 1 → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV K40 40 →
      (stateData' H0 E γ (Z, s)).J 60 ≤ K60 →
      G.Comparable κm κp (ellOf (stateData' H0 E γ (Z, s))) →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      Compact (stateData' H0 E γ (Z, s)) G (1 / 24) Cε w₀ Rs →
      C * Real.sqrt γ ≤ Hc / 32 →
      genT γ (rowX H0 E γ Hc Hp i 0 a) Z s ≤ -(74 / 100) * rowX H0 E γ Hc Hp i 0 a s Z + 1 / 8 ∧
        bracketT γ (rowX H0 E γ Hc Hp i 0 a) Z s ≤ C * γ / Hc ^ 2 := by
  obtain ⟨A0, hA0⟩ := flow_rowDrift' q J KV K40 hq hJ K60 κm κp hκ k δ lamOp hk hδ hl0 hl1 0
    (Nat.zero_le _)
  refine ⟨A0, fun sc Amin hsc hsk hsl hA Ac => ?_⟩
  obtain ⟨C, hC, H⟩ := hA0 sc Amin hsc hsk hsl hA Ac
  refine ⟨C, hC, ?_⟩
  intro Cε w₀ Rs Hc Hp i hCε hHc hHp l _ H0 E γ s Z G a hH hγ hγ1 hp hRG hJ60 hcomp hMB hcpt hCγ
  obtain ⟨hgen, hbr⟩ := H l H0 E γ s Z G a hH hγ hγ1 hp hRG hJ60 hcomp hMB
  obtain ⟨-, hc, hDs, hD0, hsum⟩ := ln_state hH hγ hp
  obtain ⟨hFt, hFz⟩ := ln_rowF_slices hH hγ hp 0 a
  obtain ⟨hN1, hN2, hr0, hr1⟩ := lowNode_normalize γ Hc Hp i hHc hHp _ Z s hFt hFz
  have hpair := ln_pair0 _ G Cε hc hD0 hsum hDs hcpt.1 a
  have hH0 := ln_ceil_pos hHc hHp i s
  have hHge := ln_ceil_ge (Hc := Hc) hHp i s
  set d := stateData' H0 E γ (Z, s) with hd
  set H := ceilH Hc Hp i s with hHdef
  set F := rowF d 0 a with hFdef
  have hF0 : 0 ≤ F := ln_rowF_nonneg d hc 0 a
  have hX0 : 0 ≤ F / H := div_nonneg hF0 hH0.le
  set r := Hp * Real.exp (-(s - i) / 100) / (100 * H) with hrdef
  set M := 6 * max Cε 0 + C * Real.sqrt γ with hM
  have hM0 : 0 ≤ M := by
    have := le_max_right Cε 0
    have := Real.sqrt_nonneg γ
    positivity
  have hMH : M / H ≤ 1 / 16 := by
    refine (div_le_div_of_nonneg_left hM0 hHc hHge).trans ?_
    rw [div_le_iff₀ hHc]
    linarith
  have hg : genT γ (fOf H0 E γ (fun d => rowF d 0 a)) Z s ≤ -(3 / 4) * F + M := by
    have e : genT γ (fOf H0 E γ (fun d => rowF d 0 a)) Z s =
        genAt H0 E γ (fun d => rowF d 0 a) Z s := rfl
    rw [e]
    refine hgen.trans ?_
    push_cast
    linarith
  have hrX : r * (F / H) ≤ (F / H) / 100 := by
    have := mul_le_mul_of_nonneg_right hr1 hX0
    linarith
  refine ⟨?_, ?_⟩
  · change genT γ (fun t Z' => fOf H0 E γ (fun d => rowF d 0 a) t Z' / ceilH Hc Hp i t) Z s ≤
      -(74 / 100) * (F / H) + 1 / 8
    rw [hN1]
    have h1 : genT γ (fOf H0 E γ (fun d => rowF d 0 a)) Z s / H ≤ (-(3 / 4) * F + M) / H :=
      div_le_div_of_nonneg_right hg hH0.le
    have e2 : (-(3 / 4) * F + M) / H = -(3 / 4) * (F / H) + M / H := by ring
    have e3 : fOf H0 E γ (fun d => rowF d 0 a) s Z = F := rfl
    rw [e3]
    linarith
  · change bracketT γ (fun t Z' => fOf H0 E γ (fun d => rowF d 0 a) t Z' / ceilH Hc Hp i t) Z s ≤
      C * γ / Hc ^ 2
    rw [hN2]
    have e : bracketT γ (fOf H0 E γ (fun d => rowF d 0 a)) Z s =
        bracketAt H0 E γ (fun d => rowF d 0 a) Z s := rfl
    rw [e]
    have hCγ0 : 0 ≤ C * γ := (mul_pos hC hγ).le
    calc bracketAt H0 E γ (fun d => rowF d 0 a) Z s / H ^ 2 ≤ C * γ / H ^ 2 :=
          div_le_div_of_nonneg_right hbr (by positivity)
      _ ≤ C * γ / Hc ^ 2 :=
          div_le_div_of_nonneg_left hCγ0 (by positivity) (pow_le_pow_left₀ hHc.le hHge 2)

/-- The shell bound at `C` gives the shell bound at any `C′ ≥ |C|`. -/
private theorem ln_shell_mono {l : ℕ} [NeZero l] {d : RespData l} {C C' : ℝ} {j : ℕ} {K : ℝ}
    (hc : ∀ a, 0 < d.mass a) (hC : |C| ≤ C') (h : Shell d C j K) : Shell d C' j K := by
  intro R hR f
  refine (h R hR f).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun a _ => mul_nonneg (hc a).le (sq_nonneg _)))
  rw [mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs C]
  exact pow_le_pow_left₀ (abs_nonneg _) hC 2

/-- The normalized drift and bracket of a row `j ≥ 60` (§9.1.4, from (9.8) and (9.10)) with the
far cutoff at one accuracy `w` depending on `C_sh, j, H'` only, chosen before `D_j(H')`. -/
theorem lowNode_drift60' (Csh : ℝ) (j : ℕ) (hj : 60 ≤ j) (H' : ℝ) :
    ∃ w : ℝ, 0 < w ∧ ∀ Rs : ℝ, ∃ Dj : ℝ, 0 < Dj ∧ ∀ q J KV K40 : ℝ, 0 ≤ q ∧ q < 1 → 1 ≤ J →
    ∀ K60 κm κp : ℝ, 0 < κm ∧ κm ≤ κp → ∀ (k : ℕ) (δ lamOp : ℝ), 600 ≤ k → 0 < δ →
      0 < lamOp → lamOp ≤ 1 → j ≤ 2 * k →
    ∃ Amin₀ : ℝ, ∀ (sc : Schedule) (Amin : ℝ), sc.Valid δ Amin → sc.k = k →
      sc.lamOp = lamOp → Amin₀ ≤ Amin → ∀ Ac : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ (Hc Hp i : ℝ), 0 < Hc → 0 ≤ Hp →
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ s : ℝ)
      (Z : Site l → ℝ) (G : Spatial.CellGrid l) (a : Site l),
      RealSym H0 → 0 < γ → γ ≤ 1 → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV K40 40 →
      (stateData' H0 E γ (Z, s)).J 60 ≤ K60 →
      G.Comparable κm κp (ellOf (stateData' H0 E γ (Z, s))) →
      MatrixBounds sc (stateData' H0 E γ (Z, s)) s G →
      (stateData' H0 E γ (Z, s)).J j ≤ ceilH Hc Hp i s → (stateData' H0 E γ (Z, s)).J 0 ≤ H' →
      Dj ≤ ceilH Hc Hp i s → Shell (stateData' H0 E γ (Z, s)) Csh j (ceilH Hc Hp i s) →
      FarCut (stateData' H0 E γ (Z, s)) w Rs →
      C * Real.sqrt γ ≤ Hc / 4 →
      genT γ (rowX H0 E γ Hc Hp i j a) Z s ≤
          -(j + 99 / 100) * rowX H0 E γ Hc Hp i j a s Z + 25 ∧
        bracketT γ (rowX H0 E γ Hc Hp i j a) Z s ≤ C * γ / Hc ^ 2 := by
  have hC1 : 0 < max |Csh| 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨w, hw, hmixw⟩ := flow_mixedTerm' j hj (max |Csh| 1) H' hC1
  refine ⟨w, hw, fun Rs => ?_⟩
  obtain ⟨Dj, hDj, hmix⟩ := hmixw Rs
  refine ⟨Dj, hDj, ?_⟩
  intro q J KV K40 hq hJ K60 κm κp hκ k δ lamOp hk hδ hl0 hl1 hjk
  obtain ⟨A0, hA0⟩ := flow_rowDrift' q J KV K40 hq hJ K60 κm κp hκ k δ lamOp hk hδ hl0 hl1 j hjk
  refine ⟨A0, fun sc Amin hsc hsk hsl hA Ac => ?_⟩
  obtain ⟨C, hC, H⟩ := hA0 sc Amin hsc hsk hsl hA Ac
  refine ⟨C, hC, ?_⟩
  intro Hc Hp i hHc hHp l _ H0 E γ s Z G a hH hγ hγ1 hp hRG hJ60 hcomp hMB hJj hJ0 hDjK hsh hfar
    hCγ
  obtain ⟨hgen, hbr⟩ := H l H0 E γ s Z G a hH hγ hγ1 hp hRG hJ60 hcomp hMB
  obtain ⟨-, hc, hDs, -, hsum⟩ := ln_state hH hγ hp
  obtain ⟨hFt, hFz⟩ := ln_rowF_slices hH hγ hp j a
  obtain ⟨hN1, hN2, hr0, hr1⟩ := lowNode_normalize γ Hc Hp i hHc hHp _ Z s hFt hFz
  have hH0 := ln_ceil_pos hHc hHp i s
  have hHge := ln_ceil_ge (Hc := Hc) hHp i s
  have hpair := hmix l (stateData' H0 E γ (Z, s)) (ceilH Hc Hp i s) a hDjK hc
    (fun a => by simpa only [RespData.P] using hsum a) hDs hJj hJ0
    (ln_shell_mono hc (le_max_left _ _) hsh) hfar
  set d := stateData' H0 E γ (Z, s) with hd
  set H := ceilH Hc Hp i s with hHdef
  set F := rowF d j a with hFdef
  have hF0 : 0 ≤ F := ln_rowF_nonneg d hc j a
  have hX0 : 0 ≤ F / H := div_nonneg hF0 hH0.le
  set r := Hp * Real.exp (-(s - i) / 100) / (100 * H) with hrdef
  have hsg : 0 ≤ C * Real.sqrt γ := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hMH : C * Real.sqrt γ / H ≤ 1 / 4 := by
    refine (div_le_div_of_nonneg_left hsg hHc hHge).trans ?_
    rw [div_le_iff₀ hHc]
    linarith
  have hg : genT γ (fOf H0 E γ (fun d => rowF d j a)) Z s ≤
      -(1 + j) * F + 6 * (4 * H + H / 12) + C * Real.sqrt γ := by
    have e : genT γ (fOf H0 E γ (fun d => rowF d j a)) Z s =
        genAt H0 E γ (fun d => rowF d j a) Z s := rfl
    rw [e]
    refine hgen.trans ?_
    linarith
  have hrX : r * (F / H) ≤ (F / H) / 100 := by
    have := mul_le_mul_of_nonneg_right hr1 hX0
    linarith
  refine ⟨?_, ?_⟩
  · change genT γ (fun t Z' => fOf H0 E γ (fun d => rowF d j a) t Z' / ceilH Hc Hp i t) Z s ≤
      -(j + 99 / 100) * (F / H) + 25
    rw [hN1]
    have h1 : genT γ (fOf H0 E γ (fun d => rowF d j a)) Z s / H ≤
        (-(1 + j) * F + 6 * (4 * H + H / 12) + C * Real.sqrt γ) / H :=
      div_le_div_of_nonneg_right hg hH0.le
    have e2 : (-(1 + j) * F + 6 * (4 * H + H / 12) + C * Real.sqrt γ) / H =
        -(1 + j) * (F / H) + 49 / 2 + C * Real.sqrt γ / H := by
      field_simp
      ring
    have e3 : fOf H0 E γ (fun d => rowF d j a) s Z = F := rfl
    rw [e3]
    linarith
  · change bracketT γ (fun t Z' => fOf H0 E γ (fun d => rowF d j a) t Z' / ceilH Hc Hp i t) Z s ≤
      C * γ / Hc ^ 2
    rw [hN2]
    have e : bracketT γ (fOf H0 E γ (fun d => rowF d j a)) Z s =
        bracketAt H0 E γ (fun d => rowF d j a) Z s := rfl
    rw [e]
    have hCγ0 : 0 ≤ C * γ := (mul_pos hC hγ).le
    calc bracketAt H0 E γ (fun d => rowF d j a) Z s / H ^ 2 ≤ C * γ / H ^ 2 :=
          div_le_div_of_nonneg_right hbr (by positivity)
      _ ≤ C * γ / Hc ^ 2 :=
          div_le_div_of_nonneg_left hCγ0 (by positivity) (pow_le_pow_left₀ hHc.le hHge 2)

section Step

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen process. -/
private theorem ln_frozen_succ {ι : Type*} [Fintype ι] (g : GridNodes n) (γ : ℝ)
    (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (ω : GridSpace ι n Ωs) (m : ℕ) :
    frozenSeq g γ guard x k₀ z₀ ω (m + 1) =
      if (frozenSeq g γ guard x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ guard x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ guard x k₀ z₀ ω m).2) :=
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On an active step whose draw is in the box, the value moves by `√v_k` times the draw. -/
private theorem ln_move {ι : Type*} [Fintype ι] (g : GridNodes n) (γ : ℝ)
    (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (ω : GridSpace ι n Ωs) (m : ℕ) (hact : frozenActive g γ guard x k₀ z₀ m ω)
    (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    (frozenSeq g γ guard x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ guard x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) := by
  rw [ln_frozen_succ, ite_eq_left ⟨hact.1, hact.2, hbox⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Off the active event, or when the draw leaves the box, the value does not move. -/
private theorem ln_stay {ι : Type*} [Fintype ι] (g : GridNodes n) (γ : ℝ)
    (guard : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬ (frozenActive g γ guard x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    (frozenSeq g γ guard x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ guard x k₀ z₀ ω m).2 := by
  rw [ln_frozen_succ, ite_eq_right fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]

/-- The step variance is nonnegative at `γ ≥ 0`. -/
private theorem ln_stepVarN_nonneg (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · have ht := g.strictMono (Fin.castSucc_lt_succ (i := (⟨k, h⟩ : Fin n)))
    unfold GridNodes.stepVar remVar
    exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ht.le)) hγ)
  · exact le_rfl

/-- A draw in the box of half-width `x`, scaled by `√v`, stays in the closed ball of radius
`√v · x`. -/
private theorem ln_mem_ball {ι : Type*} [Fintype ι] (b : ι → ℝ) (v : ℝ) {x : ℝ}
    (hx : 0 ≤ x) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    b + Real.sqrt v • w ∈ Metric.closedBall b (Real.sqrt v * x) := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
    (Real.sqrt_nonneg v)
  rw [Real.norm_eq_abs]
  exact hw y

/-- Mean value bound: on a closed ball inside `U` where `‖DF‖ ≤ K`, `|F(y) − F(b)| ≤ K r`. -/
private theorem ln_incr_le {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 3 F U) {b y : ι → ℝ} {r K : ℝ}
    (hball : Metric.closedBall b r ⊆ U)
    (hK : ∀ z ∈ Metric.closedBall b r, ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i F z‖ ≤ K)
    (hy : y ∈ Metric.closedBall b r) : |F y - F b| ≤ K * r := by
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.1 hy)
  have hb : b ∈ Metric.closedBall b r := Metric.mem_closedBall_self hr
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK b hb 1 (by simp))
  have hd : ∀ z ∈ Metric.closedBall b r, DifferentiableAt ℝ F z := fun z hz =>
    (hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hball hz))
  have hD : ∀ z ∈ Metric.closedBall b r, ‖fderiv ℝ F z‖ ≤ K := fun z hz => by
    rw [← norm_iteratedFDeriv_one]
    exact hK z hz 1 (by simp)
  have h := (convex_closedBall b r).norm_image_sub_le_of_norm_fderiv_le hd hD hb hy
  rw [Real.norm_eq_abs, ← dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hy) hK0)

/-- The one-step Taylor error is nonnegative. -/
private theorem ln_taylorErr_nonneg (d : ℕ) {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    0 ≤ taylorErr d v x := by
  unfold taylorErr gaussTail
  have h1 := Real.rpow_nonneg hv (3 / 2)
  have h2 := Real.rpow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (3 / 2)
  positivity

/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem ln_drawAt {ι : Type*} (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen process with a guard family `G θ` at a parameter `θ` measurable for the past at
`k₀` is adapted, and its active events are predictable. -/
private theorem ln_adapted {ι : Type*} [Fintype ι] {Θ : Type*} [MeasurableSpace Θ]
    (g : GridNodes n) (γ : ℝ) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ)
    (hθ : Measurable[gridPast k₀] θ) (guard : Θ → ℕ → Set (ι → ℝ))
    (hguard : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ guard p.1 k}) (x : ℝ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (hz₀ : Measurable[gridPast k₀] z₀) (m : ℕ) :
    Measurable[gridPast (k₀ + m)] (fun ω => (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).2) ∧
      MeasurableSet[gridPast (k₀ + m)]
        {ω | frozenActive g γ (guard (θ ω)) x k₀ z₀ m ω} := by
  classical
  have hθm : ∀ m, Measurable[gridPast (k₀ + m)] θ := fun m =>
    hθ.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl
  have key : ∀ m, Measurable[gridPast (k₀ + m)]
      (fun ω => (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).2) ∧
      MeasurableSet[gridPast (k₀ + m)]
        {ω | (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).1 = true} := by
    intro m
    induction m with
    | zero => exact ⟨hz₀, @MeasurableSet.const _ (gridPast (k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + m) ≤ gridPast (k₀ + (m + 1)) :=
        gridPast_mono (Nat.le_succ _)
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + (m + 1))
      have hZ : Measurable (fun ω => (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).2) :=
        ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + m)) :=
        ln_drawAt (k₀ + m)
      have hbox : MeasurableSet
          {ω : GridSpace ι n Ωs | ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hgd : MeasurableSet
          {ω | (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).2 ∈ guard (θ ω) (k₀ + m)} :=
        ((hθm (m + 1)).prodMk hZ) (hguard (k₀ + m))
      have hstep : MeasurableSet {ω | (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).2 ∈ guard (θ ω) (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x} :=
        (hle _ ih.2).inter (hgd.inter hbox)
      have hval : (fun ω => (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω (m + 1)).2) = fun ω =>
          if (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).1 = true ∧
              (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).2 ∈ guard (θ ω) (k₀ + m) ∧
              ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
            (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).2 +
              Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)
          else (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).2 := by
        funext ω
        rw [ln_frozen_succ]
        split_ifs <;> rfl
      have halive : {ω | (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω (m + 1)).1 = true} =
          {ω | (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω m).2 ∈ guard (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        ext ω
        change (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω (m + 1)).1 = true ↔ _
        rw [ln_frozen_succ]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false (by simp) h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (g.stepVarN γ (k₀ + m))))) hZ
  exact ⟨(key m).1, (key m).2.inter (((hθm m).prodMk (key m).1) (hguard (k₀ + m)))⟩

open scoped Classical in
/-- Conditioning on the past at node `k` with a parameter: for past-measurable `θ`, `Z` and a past
event `A` on which the ball conditions of `F θ` hold at `Z`, the conditional mean of the frozen
increment `D` is `(v/2) ΔF_θ(Z)` on `A` up to `K · taylorErr(|ι|, v, x)`. -/
private theorem ln_cond {ι : Type*} [Fintype ι] {Θ : Type*} [MeasurableSpace Θ]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k : Fin n)
    (θ : GridSpace ι n Ωs → Θ) (hθ : Measurable[gridPast k] θ)
    (Z : GridSpace ι n Ωs → ι → ℝ) (hZ : Measurable[gridPast k] Z) (A : Set (GridSpace ι n Ωs))
    (hA : MeasurableSet[gridPast k] A) {F : Θ → (ι → ℝ) → ℝ}
    (hFm : Measurable fun p : Θ × (ι → ℝ) => F p.1 p.2) {U : Θ → Set (ι → ℝ)}
    (hU : ∀ t, IsOpen (U t)) (hF : ∀ t, ContDiffOn ℝ 3 (F t) (U t)) {v x K : ℝ} (hv : 0 ≤ v)
    (hx : 1 ≤ x) (hK0 : 0 ≤ K)
    (hball : ∀ ω ∈ A, Metric.closedBall (Z ω) (Real.sqrt v * x) ⊆ U (θ ω))
    (hK : ∀ ω ∈ A, ∀ z ∈ Metric.closedBall (Z ω) (Real.sqrt v * x), ∀ i ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ i (F (θ ω)) z‖ ≤ K)
    (D : GridSpace ι n Ωs → ℝ)
    (hD : ∀ ω, D ω = A.indicator (fun _ => (1 : ℝ)) ω *
      ((if ω.2.1 k ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • ω.2.1 k)
        else F (θ ω) (Z ω)) - F (θ ω) (Z ω))) :
    ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      |(gridMeasure P)[D | gridPast k] ω - v / 2 * laplacianAt (F (θ ω)) (Z ω)| ≤
        K * taylorErr (Fintype.card ι) v x := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have hx0 : 0 ≤ x := by linarith
  set f : ℝ × Θ × (ι → ℝ) → (ι → ℝ) → ℝ := fun p w => p.1 *
    ((if w ∈ gaussFreezeSet x then F p.2.1 (p.2.2 + Real.sqrt v • w) else F p.2.1 p.2.2) -
      F p.2.1 p.2.2) with hfdef
  set Y : GridSpace ι n Ωs → ℝ × Θ × (ι → ℝ) :=
    fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, θ ω, Z ω) with hYdef
  have hDf : D = fun ω => f (Y ω) (ω.2.1 k) := funext hD
  have hY : Measurable[gridPast k] Y := by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact (measurable_const.indicator hA).prodMk (hθ.prodMk hZ)
  have hfreeze : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
    have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  have hf : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) =>
        F q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2) :=
      hFm.comp (f := fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) =>
        (q.1.2.1, q.1.2.2 + Real.sqrt v • q.2)) (by fun_prop)
    have h2 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) => F q.1.2.1 q.1.2.2 :=
      hFm.comp (f := fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) => (q.1.2.1, q.1.2.2)) (by fun_prop)
    have h3 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) =>
        if q.2 ∈ gaussFreezeSet x then F q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2)
        else F q.1.2.1 q.1.2.2 :=
      Measurable.ite (hfreeze.preimage measurable_snd) h1 h2
    exact (measurable_fst.comp measurable_fst).mul (h3.sub h2)
  have hstep : ∀ ω ∈ A, ∀ w : ι → ℝ,
      |(if w ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • w) else F (θ ω) (Z ω)) -
        F (θ ω) (Z ω)| ≤ K * (Real.sqrt v * x) := by
    intro ω hω w
    split_ifs with hw
    · exact ln_incr_le (hU _) (hF _) (hball ω hω) (hK ω hω) (ln_mem_ball (Z ω) v hx0 hw)
    · rw [sub_self, abs_zero]
      exact mul_nonneg hK0 (mul_nonneg (Real.sqrt_nonneg v) hx0)
  have hint : Integrable (fun ω => f (Y ω) (ω.2.1 k)) (gridMeasure P) := by
    have hG : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 k :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    refine Integrable.of_bound
      (hf.comp ((hY.mono (gridPast_le _) le_rfl).prodMk hG)).aestronglyMeasurable
      (K * (Real.sqrt v * x)) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ A
    · simp only [hfdef, hYdef, Set.indicator_of_mem hω, one_mul]
      exact hstep ω hω _
    · simp only [hfdef, hYdef, Set.indicator_of_notMem hω, zero_mul, abs_zero]
      exact mul_nonneg hK0 (mul_nonneg (Real.sqrt_nonneg v) hx0)
  have hce := grid_freeze P k Y hY f hf hint
  rw [hDf]
  filter_upwards [hce] with ω hω hmem
  rw [hω]
  have hYω : ∀ w, f (Y ω) w =
      (if w ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • w) else F (θ ω) (Z ω)) -
        F (θ ω) (Z ω) := fun w => by
    simp only [hfdef, hYdef, Set.indicator_of_mem hmem, one_mul]
  have hint2 : Integrable
      (fun w => if w ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • w) else F (θ ω) (Z ω))
      (stdGauss ι) := by
    have hFθ : Measurable (F (θ ω)) := hFm.comp (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound (Measurable.ite hfreeze
      (hFθ.comp (f := fun w : ι → ℝ => Z ω + Real.sqrt v • w) (by fun_prop))
      measurable_const).aestronglyMeasurable (K * (Real.sqrt v * x) + |F (θ ω) (Z ω)|)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ _)).trans
      (add_le_add (hstep ω hmem w) le_rfl)
  rw [integral_congr_ae (ae_of_all _ hYω), integral_sub hint2 (integrable_const _), integral_const,
    probReal_univ, one_smul]
  exact gaussStep_taylor (hU _) (hF _) (Z ω) hv hx (hball ω hmem) (hK ω hmem)

end Step

/-- The one-step conditional mean of `resp_step_condMean` with a parameter `θ` measurable for
the past at `k₀`: guard family `guard θ` and functional `F θ` jointly measurable in `(θ, Z)`
(§9.1.3, the base `H₀(ω)` of §9.1.1). -/
theorem resp_step_condMean' {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : Type*} [MeasurableSpace Θ]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ}
    (hγ : 0 < γ) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ) (hθ : Measurable[gridPast k₀] θ)
    (guard : Θ → ℕ → Set (ι → ℝ))
    (hguard : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ guard p.1 k}) {x K : ℝ}
    (hx : 1 ≤ x) (hK0 : 0 ≤ K) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (hz₀ : Measurable[gridPast k₀] z₀) (F : Θ → ℕ → (ι → ℝ) → ℝ)
    (hFm : ∀ k, Measurable fun p : Θ × (ι → ℝ) => F p.1 k p.2) (U : Θ → ℕ → Set (ι → ℝ))
    (hU : ∀ t k, IsOpen (U t k)) (hF : ∀ t k, ContDiffOn ℝ 3 (F t k) (U t k)) (j : ℕ)
    (hball : ∀ t, ∀ z ∈ guard t (k₀ + j),
      Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x) ⊆ U t (k₀ + j + 1))
    (hK : ∀ t, ∀ z ∈ guard t (k₀ + j),
      ∀ z' ∈ Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x), ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (F t (k₀ + j + 1)) z'‖ ≤ K) :
    ∀ᵐ ω ∂gridMeasure P, frozenActive g γ (guard (θ ω)) x k₀ z₀ j ω →
      |(gridMeasure P)[fun ω' =>
          F (θ ω') (k₀ + j + 1) (frozenSeq g γ (guard (θ ω')) x k₀ z₀ ω' (j + 1)).2 -
            F (θ ω') (k₀ + j + 1) (frozenSeq g γ (guard (θ ω')) x k₀ z₀ ω' j).2 |
            gridPast (k₀ + j)] ω -
        g.stepVarN γ (k₀ + j) / 2 *
          laplacianAt (F (θ ω) (k₀ + j + 1)) (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω j).2| ≤
      K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + j)) x := by
  classical
  have hx0 : 0 ≤ x := by linarith
  have hv : 0 ≤ g.stepVarN γ (k₀ + j) := ln_stepVarN_nonneg g hγ.le _
  by_cases h : k₀ + j < n
  · obtain ⟨hZ, hA⟩ := ln_adapted g γ k₀ θ hθ guard hguard x z₀ hz₀ j
    have hθj : Measurable[gridPast (k₀ + j)] θ :=
      hθ.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl
    refine ln_cond P ⟨k₀ + j, h⟩ θ hθj (fun ω => (frozenSeq g γ (guard (θ ω)) x k₀ z₀ ω j).2) hZ
      {ω | frozenActive g γ (guard (θ ω)) x k₀ z₀ j ω} hA (F := fun t => F t (k₀ + j + 1))
      (hFm _) (fun t => hU t _) (fun t => hF t _) hv hx hK0
      (fun ω hω => hball _ _ hω.2) (fun ω hω => hK _ _ hω.2) _ fun ω => ?_
    have hd : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, h⟩ := dite_eq_left h
    by_cases hact : frozenActive g γ (guard (θ ω)) x k₀ z₀ j ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | frozenActive g γ (guard (θ ω)) x k₀ z₀ j ω} from
        hact), one_mul]
      by_cases hbox : ∀ y, |drawAt ω (k₀ + j) y| ≤ x
      · rw [ln_move g γ (guard (θ ω)) x k₀ z₀ ω j hact hbox, ite_eq_left, hd]
        exact hd ▸ hbox
      · rw [ln_stay g γ (guard (θ ω)) x k₀ z₀ ω j fun h' => hbox h'.2, ite_eq_right]
        exact hd ▸ hbox
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | frozenActive g γ (guard (θ ω)) x k₀ z₀ j ω} from
        hact), zero_mul, ln_stay g γ (guard (θ ω)) x k₀ z₀ ω j fun h' => hact h'.1, sub_self]
  · have hv0 : g.stepVarN γ (k₀ + j) = 0 := by rw [GridNodes.stepVarN, dite_eq_right h]
    have hinc : (fun ω' =>
        F (θ ω') (k₀ + j + 1) (frozenSeq g γ (guard (θ ω')) x k₀ z₀ ω' (j + 1)).2 -
          F (θ ω') (k₀ + j + 1) (frozenSeq g γ (guard (θ ω')) x k₀ z₀ ω' j).2) = 0 := by
      funext ω'
      have hstay : (frozenSeq g γ (guard (θ ω')) x k₀ z₀ ω' (j + 1)).2 =
          (frozenSeq g γ (guard (θ ω')) x k₀ z₀ ω' j).2 := by
        by_cases hm : frozenActive g γ (guard (θ ω')) x k₀ z₀ j ω' ∧
            ∀ y, |drawAt ω' (k₀ + j) y| ≤ x
        · rw [ln_move g γ (guard (θ ω')) x k₀ z₀ ω' j hm.1 hm.2, hv0, Real.sqrt_zero, zero_smul,
            add_zero]
        · exact ln_stay g γ (guard (θ ω')) x k₀ z₀ ω' j hm
      rw [hstay, sub_self, Pi.zero_apply]
    refine Filter.Eventually.of_forall fun ω _ => ?_
    rw [hinc, condExp_zero, Pi.zero_apply, hv0, zero_div, zero_mul, sub_self, abs_zero]
    exact mul_nonneg hK0 (ln_taylorErr_nonneg _ le_rfl hx0)

/-- The derivative of `f/H` at a point where `f` is differentiable. -/
private theorem ln_quot_deriv {Hc Hp : ℝ} (hHc : 0 < Hc) (hHp : 0 ≤ Hp) (i : ℝ) {f : ℝ → ℝ}
    {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun s => f s / ceilH Hc Hp i s)
      (deriv f t * (ceilH Hc Hp i t)⁻¹ +
        f t * (Hp * Real.exp (-(t - i) / 100) / (100 * ceilH Hc Hp i t ^ 2))) t := by
  have h := hf.hasDerivAt.fun_mul (ln_inv_deriv hHc hHp i t)
  have e : (fun s => f s / ceilH Hc Hp i s) = fun s => f s * (ceilH Hc Hp i s)⁻¹ :=
    funext fun s => div_eq_mul_inv _ _
  rw [e]
  exact h

/-- The time part of one grid step of a normalized functional `f/H`, `H` the ceiling (9.5)
 (§9.1.4): with the time Taylor bound `K(t′ − t)²` of `f` and
`|f′(t)| ≤ K`, the Taylor error of `f/H` is at most
`(t′ − t)²(K/H° + K/(100H°) + 3|f(t)|/(10⁴H°))`. -/
theorem lowNode_timeStep (Hc Hp i K t t' : ℝ) (f : ℝ → ℝ) (hHc : 0 < Hc) (hHp : 0 ≤ Hp)
    (htt : t ≤ t') (hf : DifferentiableAt ℝ f t)
    (hT : |f t' - f t - (t' - t) * deriv f t| ≤ K * (t' - t) ^ 2) (hD : |deriv f t| ≤ K) :
    |f t' / ceilH Hc Hp i t' - f t / ceilH Hc Hp i t -
        (t' - t) * deriv (fun s => f s / ceilH Hc Hp i s) t| ≤
      (t' - t) ^ 2 * (K / Hc + K / (100 * Hc) + 3 * |f t| / (10 ^ 4 * Hc)) := by
  rw [(ln_quot_deriv hHc hHp i hf).deriv]
  have hK : 0 ≤ K := (abs_nonneg _).trans hD
  have hΔ : 0 ≤ t' - t := by linarith
  set Δ := t' - t with hΔdef
  set g't := Hp * Real.exp (-(t - i) / 100) / (100 * ceilH Hc Hp i t ^ 2)
  have hH' := ln_ceil_pos hHc hHp i t'
  have hgt' : |(ceilH Hc Hp i t')⁻¹| ≤ 1 / Hc := by
    rw [abs_of_pos (inv_pos.2 hH'), one_div]
    exact inv_anti₀ hHc (ln_ceil_ge hHp i t')
  have hB := ln_inv_incr hHc hHp i htt
  have hC := ln_inv_taylor hHc hHp i htt
  have key : f t' / ceilH Hc Hp i t' - f t / ceilH Hc Hp i t -
      Δ * (deriv f t * (ceilH Hc Hp i t)⁻¹ + f t * g't) =
      (ceilH Hc Hp i t')⁻¹ * (f t' - f t - Δ * deriv f t) +
        Δ * deriv f t * ((ceilH Hc Hp i t')⁻¹ - (ceilH Hc Hp i t)⁻¹) +
        f t * ((ceilH Hc Hp i t')⁻¹ - (ceilH Hc Hp i t)⁻¹ - Δ * g't) := by
    simp only [div_eq_mul_inv]
    ring
  rw [key]
  have h1 : |(ceilH Hc Hp i t')⁻¹ * (f t' - f t - Δ * deriv f t)| ≤ 1 / Hc * (K * Δ ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hgt' hT (abs_nonneg _) (by positivity)
  have h2 : |Δ * deriv f t * ((ceilH Hc Hp i t')⁻¹ - (ceilH Hc Hp i t)⁻¹)| ≤
      Δ * K * (Δ / (100 * Hc)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hΔ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hD hΔ) hB (abs_nonneg _) (by positivity)
  have h3 : |f t * ((ceilH Hc Hp i t')⁻¹ - (ceilH Hc Hp i t)⁻¹ - Δ * g't)| ≤
      |f t| * (Δ ^ 2 / (10 ^ 4 * Hc)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)
  have hf0 : 0 ≤ |f t| := abs_nonneg _
  have e : 1 / Hc * (K * Δ ^ 2) + Δ * K * (Δ / (100 * Hc)) + |f t| * (Δ ^ 2 / (10 ^ 4 * Hc)) =
      Δ ^ 2 * (K / Hc + K / (100 * Hc) + |f t| / (10 ^ 4 * Hc)) := by
    field_simp
  have h4 : |f t| / (10 ^ 4 * Hc) ≤ 3 * |f t| / (10 ^ 4 * Hc) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc _ ≤ _ := abs_add_three _ _ _
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3
    _ = _ := e
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

section Meas

variable {l : ℕ} [NeZero l]

/-- The row functional is jointly Borel in the real symmetric base matrix and the state. -/
private theorem ln_rowF_meas (E γ : ℝ) (hγ : 0 < γ) (j : ℕ) (a : Site l) :
    Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
      rowF (stateData' q.1.1 E γ q.2) j a := by
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hy : ∀ x, Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => (rootField' q.1.1 E γ q.2 x).im := fun x =>
    Complex.measurable_im.comp (hν.eval (a := x))
  have hGe : ∀ x z, Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => stateG' q.1.1 E γ q.2 x z := fun x z => hG.eval_matrix
  have hs : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
  unfold rowF
  simp only [RespData.mass, RespData.D, RespData.C, RespData.rho, RespData.h, RespData.y,
    stateData', remVar, Matrix.of_apply]
  refine Finset.measurable_sum _ fun x _ => ?_
  have := hy x
  have := hy a
  have := hGe x a
  fun_prop

/-- A state lies in the root domain iff the root field there is nonzero (a positive root has
`Im ν > 0`). -/
private theorem ln_domain_iff (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) : p ∈ rootDomain' H0 E γ ↔ rootField' H0 E γ p ≠ 0 := by
  classical
  constructor
  · intro h h0
    have e : rootField' H0 E γ p = h.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true h)
    obtain ⟨q, hq⟩ := h.choose_spec
    have hy := hq.1.2.2 ((0 : ZMod l), (0 : ZMod l))
    rw [← e, h0] at hy
    simp at hy
  · intro h
    by_contra hp
    apply h
    unfold rootField'
    exact dite_eq_right_of_eq_false (eq_false hp)

/-- Off the root domain the row functional vanishes (`c = hy² = 0`). -/
private theorem ln_rowF_off {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {p : (Site l → ℝ) × ℝ}
    (hp : p ∉ rootDomain' H0 E γ) (j : ℕ) (a : Site l) : rowF (stateData' H0 E γ p) j a = 0 := by
  have h0 : rootField' H0 E γ p = 0 := by
    by_contra h
    exact hp ((ln_domain_iff H0 E γ p).2 h)
  refine Finset.sum_eq_zero fun x _ => ?_
  simp [RespData.mass, RespData.y, stateData', h0]

/-- The row functional is nonnegative at every state for `γ > 0`. -/
private theorem ln_rowF_nonneg' (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (j : ℕ) (a : Site l) : 0 ≤ rowF (stateData' H0 E γ p) j a := by
  refine Finset.sum_nonneg fun x _ => ?_
  have hh : 0 ≤ (stateData' H0 E γ p).h :=
    div_nonneg (mul_pos hγ (Real.exp_pos _)).le (one_div_pos.2 hγ).le
  have hc : 0 ≤ (stateData' H0 E γ p).mass x := mul_nonneg hh (sq_nonneg _)
  have h0 : 0 ≤ (stateData' H0 E γ p).rho x a :=
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  positivity

end Meas

/-- `e^{−u} ≤ 1 − u + u²/2` for `u ≥ 0`. -/
private theorem ln_exp_neg_le {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  set ψ : ℝ → ℝ := fun w => Real.exp w * (1 - w + w ^ 2 / 2) with hψ
  have hd : ∀ w, HasDerivAt ψ (Real.exp w * (w ^ 2 / 2)) w := fun w => by
    have hq : HasDerivAt (fun w : ℝ => 1 - w + w ^ 2 / 2) (-1 + w) w := by
      have := ((hasDerivAt_id' w).const_sub 1).add ((hasDerivAt_pow 2 w).div_const 2)
      convert this using 1
      norm_num
    have h := (Real.hasDerivAt_exp w).fun_mul hq
    convert h using 1
    ring
  have hmono : Monotone ψ := monotone_of_deriv_nonneg (fun w => (hd w).differentiableAt)
    fun w => by rw [(hd w).deriv]; positivity
  have h1 : (1 : ℝ) ≤ Real.exp u * (1 - u + u ^ 2 / 2) := by
    have := hmono hu
    simpa [hψ] using this
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-u)
  nlinarith

/-- One grid step: `t_k ≤ t_{k+1}`, `t_k ≥ 0`, and the step variance is `Δβ_{t_k}` up to
`β_{t_k}Δ²/2`, `Δ = t_{k+1} − t_k`. -/
private theorem ln_step {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    gridTime g k ≤ gridTime g (k + 1) ∧ 0 ≤ gridTime g k ∧
      |g.stepVarN γ k - (gridTime g (k + 1) - gridTime g k) * remVar γ (gridTime g k)| ≤
        remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) ^ 2 / 2 := by
  have hmono := g.strictMono.monotone
  have h1 : gridTime g k ≤ gridTime g (k + 1) :=
    hmono (Fin.mk_le_mk.2 (min_le_min_right _ (Nat.le_succ k)))
  have h0 : 0 ≤ gridTime g k := by
    rw [← g.time_zero]
    exact hmono (Fin.zero_le _)
  have hβ : 0 ≤ remVar γ (gridTime g k) := mul_nonneg hγ (Real.exp_pos _).le
  refine ⟨h1, h0, ?_⟩
  by_cases h : k < n
  · have e1 : gridTime g k = g.time (Fin.castSucc ⟨k, h⟩) := by
      unfold gridTime
      congr 1
      exact Fin.ext (min_eq_left h.le)
    have e2 : gridTime g (k + 1) = g.time (Fin.succ ⟨k, h⟩) := by
      unfold gridTime
      congr 1
      exact Fin.ext (min_eq_left h)
    have ev : g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
      rw [GridNodes.stepVarN, dite_eq_left h, GridNodes.stepVar, e1, e2]
    set t := gridTime g k
    set Δ := gridTime g (k + 1) - t with hΔ
    have hΔ0 : 0 ≤ Δ := by linarith
    have ee : remVar γ (gridTime g (k + 1)) = remVar γ t * Real.exp (-Δ) := by
      unfold remVar
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      rw [hΔ]
      ring
    rw [ev, ee]
    have hlo := Real.add_one_le_exp (-Δ)
    have hhi := ln_exp_neg_le hΔ0
    have e3 : remVar γ t - remVar γ t * Real.exp (-Δ) - Δ * remVar γ t =
        -(remVar γ t * (Real.exp (-Δ) - 1 + Δ)) := by ring
    rw [e3, abs_neg, abs_of_nonneg (mul_nonneg hβ (by linarith))]
    have := mul_le_mul_of_nonneg_left (show Real.exp (-Δ) - 1 + Δ ≤ Δ ^ 2 / 2 by linarith) hβ
    linarith
  · have hv : g.stepVarN γ k = 0 := by rw [GridNodes.stepVarN, dite_eq_right h]
    have ht : gridTime g (k + 1) = gridTime g k := by
      have hk : n ≤ k := not_lt.1 h
      simp only [gridTime, Nat.min_eq_right hk, Nat.min_eq_right (hk.trans (Nat.le_succ k))]
    rw [hv, ht]
    simp

/-- `|Δf(Z)| ≤ |ι| · ‖D²f(Z)‖`. -/
private theorem ln_lap_le {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (Z : ι → ℝ) : |laplacianAt f Z| ≤ Fintype.card ι * ‖iteratedFDeriv ℝ 2 f Z‖ := by
  classical
  unfold laplacianAt
  have hs : ∀ y : ι, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := fun y =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => by
      by_cases h : x = y
      · subst h
        simp
      · simp [h]
  have hterm : ∀ y : ι, |iteratedFDeriv ℝ 2 f Z (fun _ => Pi.single y 1)| ≤
      ‖iteratedFDeriv ℝ 2 f Z‖ := fun y => by
    have h := (iteratedFDeriv ℝ 2 f Z).le_opNorm (fun _ => Pi.single y 1)
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have hp : ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) (hs y)
    calc ‖iteratedFDeriv ℝ 2 f Z‖ * ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤
        ‖iteratedFDeriv ℝ 2 f Z‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = _ := mul_one _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun y _ => hterm y).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The error sum of one normalized grid step: the spatial conditional mean, the time Taylor
error, the variance mismatch `(v − Δβ)/2·ΔX(t′)` and the Laplacian increment `Δβ/2·(ΔX(t′) − ΔX(t))`
add up to at most `N·taylorErr/H° + Δ²(2|Λ|N + |F|)/H°`. -/
private theorem ln_step_alg {CE LX' LX Xt' Xt dX β v Δ N Hc F Λ T : ℝ}
    (hA : |CE - v / 2 * LX'| ≤ N / Hc * T)
    (hB : |Xt' - Xt - Δ * dX| ≤ Δ ^ 2 * (N / Hc + N / (100 * Hc) + 3 * |F| / (10 ^ 4 * Hc)))
    (hv : |v - Δ * β| ≤ β * Δ ^ 2 / 2) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hΔ : 0 ≤ Δ)
    (hL' : |LX'| ≤ Λ * N / Hc) (hLi : |LX' - LX| ≤ Δ * (N / Hc + Λ * N / (100 * Hc)))
    (hΛ : 1 ≤ Λ) (hN : 0 ≤ N) (hHc : 0 < Hc) :
    |CE + (Xt' - Xt) - Δ * (dX + β / 2 * LX)| ≤
      N * T / Hc + Δ ^ 2 * (2 * Λ * N + |F|) / Hc := by
  have e : CE + (Xt' - Xt) - Δ * (dX + β / 2 * LX) =
      (CE - v / 2 * LX') + (Xt' - Xt - Δ * dX) + (v - Δ * β) / 2 * LX' +
        Δ * β / 2 * (LX' - LX) := by ring
  rw [e]
  have h3 : |(v - Δ * β) / 2 * LX'| ≤ Δ ^ 2 / 4 * (Λ * N / Hc) := by
    rw [abs_mul, abs_div, abs_two]
    have h := div_le_div_of_nonneg_right hv (zero_le_two (α := ℝ))
    have hb : β * Δ ^ 2 / 2 / 2 ≤ Δ ^ 2 / 4 := by nlinarith [sq_nonneg Δ]
    exact mul_le_mul (h.trans hb) hL' (abs_nonneg _) (by positivity)
  have h4 : |Δ * β / 2 * (LX' - LX)| ≤ Δ / 2 * (Δ * (N / Hc + Λ * N / (100 * Hc))) := by
    rw [abs_mul, abs_div, abs_two, abs_mul, abs_of_nonneg hΔ, abs_of_nonneg hβ0]
    have hb : Δ * β / 2 ≤ Δ / 2 := by nlinarith
    exact mul_le_mul hb hLi (abs_nonneg _) (by positivity)
  have hF0 : 0 ≤ |F| := abs_nonneg _
  have hNΛ : N ≤ Λ * N := le_mul_of_one_le_left hN hΛ
  have hsum : Δ ^ 2 * (N / Hc + N / (100 * Hc) + 3 * |F| / (10 ^ 4 * Hc)) +
      Δ ^ 2 / 4 * (Λ * N / Hc) + Δ / 2 * (Δ * (N / Hc + Λ * N / (100 * Hc))) ≤
      Δ ^ 2 * (2 * Λ * N + |F|) / Hc := by
    have e2 : Δ ^ 2 * (N / Hc + N / (100 * Hc) + 3 * |F| / (10 ^ 4 * Hc)) +
        Δ ^ 2 / 4 * (Λ * N / Hc) + Δ / 2 * (Δ * (N / Hc + Λ * N / (100 * Hc))) =
        Δ ^ 2 * ((151 / 100) * N + (51 / 200) * (Λ * N) + 3 / 10 ^ 4 * |F|) / Hc := by
      field_simp
      ring
    rw [e2]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hHc.le
    nlinarith
  have hT : N / Hc * T = N * T / Hc := by ring
  calc _ ≤ |CE - v / 2 * LX'| + |Xt' - Xt - Δ * dX| + |(v - Δ * β) / 2 * LX'| +
        |Δ * β / 2 * (LX' - LX)| := by
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
    _ ≤ N / Hc * T + Δ ^ 2 * (N / Hc + N / (100 * Hc) + 3 * |F| / (10 ^ 4 * Hc)) +
        Δ ^ 2 / 4 * (Λ * N / Hc) + Δ / 2 * (Δ * (N / Hc + Λ * N / (100 * Hc))) := by
        gcongr
    _ ≤ _ := by rw [hT]; linarith

/-- `|(fderiv f p)(0, 1)| ≤ ‖Df(p)‖`: the time derivative of a joint functional along `s ↦ (Z, s)`
is bounded by its first derivative. -/
private theorem ln_time_deriv_le {l : ℕ} [NeZero l] {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ}
    {t : ℝ} (hF : DifferentiableAt ℝ F (Z, t)) :
    |deriv (fun s => F (Z, s)) t| ≤ ‖iteratedFDeriv ℝ 1 F (Z, t)‖ := by
  have hline : HasDerivAt (fun s : ℝ => (Z, s)) ((0 : Site l → ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t Z).prodMk (hasDerivAt_id t)
  have hc := hF.hasFDerivAt.comp_hasDerivAt t hline
  rw [show (fun s => F (Z, s)) = F ∘ fun s : ℝ => (Z, s) from rfl, hc.deriv,
    norm_iteratedFDeriv_one, ← Real.norm_eq_abs]
  refine ((fderiv ℝ F (Z, t)).le_opNorm _).trans ?_
  have h1 : ‖((0 : Site l → ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [h1, mul_one]

/-- One grid step of the normalized row `X_{j,a}` along the run of §9.1.3
(§9.1.4), with the caps of the row moments at `N_g^{A_F}`: on an active node the
conditional mean of the spatial increment plus the time increment is `Δ·genT X` up to
`N_g^{A_F}taylorErr/H° + Δ²(2|Λ|N_g^{A_F} + |F|)/H°`; on an active node inside the box the
spatial increment is its linear part `√v ∇X·w` up to `N_g^{A_F}v x²/(2H°)`. -/
theorem lowNode_runStep (q aH : ℝ) (hq : 0 ≤ q ∧ q < 1) (jmax : ℕ) :
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng D Hc Hp i : ℝ) (j : ℕ)
      (a : Site l) (m : ℕ),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp.q = q → r.BaseOK →
      (∀ ω, BaseMat (r.H0 ω) aH ((l : ℝ) ^ 2)) → gridTime r.g n ≤ pVol l →
      Measurable[gridPast r.k₀] r.z₀ → 0 < Hc → 0 ≤ Hp → j ≤ jmax →
      (∀ᵐ ω ∂gridMeasure P, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
        |(gridMeasure P)[fun ω' =>
            rowX (r.H0 ω') r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω' (m + 1)).2 -
              rowX (r.H0 ω') r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω' m).2 |
              gridPast (r.k₀ + m)] ω +
            (rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω m).2 -
              rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t m) (r.st ω m).2) -
            (r.t (m + 1) - r.t m) *
              genT r.γ (rowX (r.H0 ω) r.E r.γ Hc Hp i j a) (r.st ω m).2 (r.t m)| ≤
          Ng ^ AF * taylorErr (Fintype.card (Site l)) (r.g.stepVarN r.γ (r.k₀ + m)) r.x / Hc +
            (r.t (m + 1) - r.t m) ^ 2 *
              (2 * Fintype.card (Site l) * Ng ^ AF + |rowF (r.dat ω m) j a|) / Hc) ∧
      ∀ ω, frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω →
        (∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x) →
        |rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω (m + 1)).2 -
            rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω m).2 -
            Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) *
              fderiv ℝ (rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1))) (r.st ω m).2
                (drawAt ω (r.k₀ + m))| ≤
          Ng ^ AF * r.g.stepVarN r.γ (r.k₀ + m) * r.x ^ 2 / (2 * Hc) := by
  obtain ⟨c, hc, a₀, a₂, C, Hrow⟩ := derivCaps_rowF' q hq aH jmax
  obtain ⟨AF0g, Hg⟩ := derivCaps_grid c a₀ a₂ C hc
  refine ⟨max AF0g (max a₂ 0 + 1), fun AF hAF => ?_⟩
  obtain ⟨N0g, Hg⟩ := Hg AF ((le_max_left _ _).trans hAF)
  refine ⟨max N0g (max C 1), ?_⟩
  intro l _ n Ωs _ P _ r Ng D Hc Hp i j a m hsz hE hq' hB hBM hT hz hHc hHp hj
  obtain ⟨hγ, hγ1, hγV, hN0, hlN, hmesh, hx1, -, hxN⟩ := hsz
  have hγ1' : 1 ≤ 1 / r.γ := by rw [le_div_iff₀ hγ]; linarith
  have hNg1 : 1 ≤ Ng := hγ1'.trans (hγV.trans hlN)
  have hNg0 : 0 < Ng := by linarith
  have hmesh' : r.g.MeshCond Ng (2 * AF + 10) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hNg1 (by linarith))
  have hN0g : N0g ≤ Ng := (le_max_left _ _).trans hN0
  have hCN : C ≤ Ng := ((le_max_left _ _).trans (le_max_right _ _)).trans hN0
  have hx0 : 0 ≤ r.x := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hN : 0 ≤ Ng ^ AF := Real.rpow_nonneg hNg0.le _
  -- the joint cap `C V^{a₂}` is at most `N_g^{A_F}`
  have hCV : C * ((l : ℝ) ^ 2) ^ a₂ ≤ Ng ^ AF := by
    have hA2 : 0 ≤ max a₂ 0 := le_max_right _ _
    have hVa : ((l : ℝ) ^ 2) ^ a₂ ≤ Ng ^ max a₂ 0 :=
      (Real.rpow_le_rpow_of_exponent_le hV1 (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by positivity) hlN hA2)
    rcases le_or_gt C 0 with hC0 | hC0
    · exact (mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity)).trans hN
    · calc C * ((l : ℝ) ^ 2) ^ a₂ ≤ Ng * Ng ^ max a₂ 0 := mul_le_mul hCN hVa (by positivity)
            hNg0.le
        _ = Ng ^ (max a₂ 0 + 1) := by rw [Real.rpow_add hNg0, Real.rpow_one, mul_comm]
        _ ≤ Ng ^ AF :=
            Real.rpow_le_rpow_of_exponent_le hNg1 ((le_max_right _ _).trans hAF)
  -- node times
  have htime : ∀ k, 0 ≤ gridTime r.g k ∧ gridTime r.g k ≤ 1 + Real.log ((l : ℝ) ^ 2) := by
    intro k
    have hkn : gridTime r.g k ≤ gridTime r.g n :=
      r.g.strictMono.monotone (Fin.mk_le_mk.2 ((min_le_right k n).trans (min_self n).ge))
    exact ⟨(ln_step r.g hγ.le k).2.1, hkn.trans hT⟩
  -- joint caps and grid caps of `F_{j,a}` along the guard of any base matrix
  have hcap : ∀ H : Matrix (Site l) (Site l) ℂ, BaseMat H aH ((l : ℝ) ^ 2) → ∀ k,
      ∀ Z ∈ respGuardSet' H r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k,
      JointCap (fun p => rowF (stateData' H r.E r.γ p) j a) Z (gridTime r.g k)
        (c * ((l : ℝ) ^ 2) ^ (-a₀)) (C * ((l : ℝ) ^ 2) ^ a₂) := by
    intro H hBH k Z hZ
    have hcp : CappedPt H r.E r.γ q ((l : ℝ) ^ 2) Z (gridTime r.g k) :=
      ⟨hZ.1, hq' ▸ hZ.2.1.1, hZ.2.2⟩
    exact Hrow l H r.E r.γ ((l : ℝ) ^ 2) (gridTime r.g k) Z hBH hE hγ hγ1 hV1 hγV le_rfl
      (htime k).1 (htime k).2 hcp j a hj
  have hgrid := fun (H : Matrix (Site l) (Site l) ℂ) (hBH : BaseMat H aH ((l : ℝ) ^ 2)) =>
    Hg l n r.g r.γ Ng r.x
      (respGuardSet' H r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g)
      (fun s Z => rowF (stateData' H r.E r.γ (Z, s)) j a) hγ hγ1 hN0g hlN hmesh' hxN
      (hcap H hBH)
  -- the caps `N_g^{A_F}/H°` of the normalized row on the step balls
  have hXcap : ∀ H : Matrix (Site l) (Site l) ℂ, BaseMat H aH ((l : ℝ) ^ 2) → ∀ k,
      ∀ Z ∈ respGuardSet' H r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k,
      ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (r.g.stepVarN r.γ k) * r.x),
        ContDiffAt ℝ 3 (rowX H r.E r.γ Hc Hp i j a (gridTime r.g (k + 1))) Z' ∧
          ∀ i' ∈ Finset.Icc 1 3,
            ‖iteratedFDeriv ℝ i' (rowX H r.E r.γ Hc Hp i j a (gridTime r.g (k + 1))) Z'‖ ≤
              Ng ^ AF / Hc := by
    intro H hBH k Z hZ Z' hZ'
    obtain ⟨hcd, hb⟩ := (hgrid H hBH k Z hZ).1 Z' hZ'
    have hH := ln_ceil_pos hHc hHp i (gridTime r.g (k + 1))
    have hHge := ln_ceil_ge (Hc := Hc) hHp i (gridTime r.g (k + 1))
    refine ⟨hcd.div_const _, fun i' hi' => ?_⟩
    have hi3 : (i' : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.1 hi').2
    have e := ln_norm_iter_div (f := fun Z => rowF (stateData' H r.E r.γ (Z,
      gridTime r.g (k + 1))) j a) (hcd.of_le hi3) hH
    change ‖iteratedFDeriv ℝ i' (fun Z => rowF (stateData' H r.E r.γ (Z,
      gridTime r.g (k + 1))) j a / ceilH Hc Hp i (gridTime r.g (k + 1))) Z'‖ ≤ _
    rw [e]
    exact (div_le_div_of_nonneg_right (hb i' hi') hH.le).trans
      (div_le_div_of_nonneg_left hN hHc hHge)
  have hUopen : ∀ (f : (Site l → ℝ) → ℝ), IsOpen {Z | ContDiffAt ℝ 3 f Z} := fun f =>
    isOpen_iff_mem_nhds.2 fun Z hZ => hZ.eventually (by simp)
  have hUcd : ∀ (f : (Site l → ℝ) → ℝ), ContDiffOn ℝ 3 f {Z | ContDiffAt ℝ 3 f Z} :=
    fun f Z hZ => hZ.contDiffWithinAt
  -- the conditional mean of the spatial increment (parameter `H₀(ω)`)
  have hguardΘ : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ //
      BaseMat H aH ((l : ℝ) ^ 2)} × (Site l → ℝ) | p.2 ∈ respGuardSet' p.1.1 r.E r.γ r.gp.q
        r.gp.J r.gp.Ac r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k} := by
    intro k
    have h := stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
      ((l : ℝ) ^ 2) 40 r.g k
    have hφ : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ //
        BaseMat H aH ((l : ℝ) ^ 2)} × (Site l → ℝ) =>
        ((⟨p.1.1, p.1.2.1⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), p.2) :=
      (measurable_subtypeVal.comp measurable_fst).subtype_mk.prodMk measurable_snd
    exact hφ h
  have hFmΘ : ∀ k, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ //
      BaseMat H aH ((l : ℝ) ^ 2)} × (Site l → ℝ) =>
      rowX p.1.1 r.E r.γ Hc Hp i j a (gridTime r.g k) p.2 := by
    intro k
    have h := ln_rowF_meas (l := l) r.E r.γ hγ j a
    have hφ : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ //
        BaseMat H aH ((l : ℝ) ^ 2)} × (Site l → ℝ) =>
        ((⟨p.1.1, p.1.2.1⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
          (p.2, gridTime r.g k)) :=
      (measurable_subtypeVal.comp measurable_fst).subtype_mk.prodMk
        (measurable_snd.prodMk measurable_const)
    exact (h.comp hφ).div_const _
  have hθ : Measurable[gridPast r.k₀] fun ω =>
      (⟨r.H0 ω, hBM ω⟩ : {H : Matrix (Site l) (Site l) ℂ // BaseMat H aH ((l : ℝ) ^ 2)}) :=
    hB.1.subtype_mk
  have hcm := resp_step_condMean' P r.g hγ r.k₀ _ hθ
    (fun t k => respGuardSet' t.1 r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
      ((l : ℝ) ^ 2) 40 r.g k) hguardΘ hx1 (K := Ng ^ AF / Hc) (by positivity) r.z₀ hz
    (fun t k Z => rowX t.1 r.E r.γ Hc Hp i j a (gridTime r.g k) Z) hFmΘ
    (fun t k => {Z | ContDiffAt ℝ 3 (rowX t.1 r.E r.γ Hc Hp i j a (gridTime r.g k)) Z})
    (fun t k => hUopen _) (fun t k => hUcd _) m
    (fun t z hz Z' hZ' => (hXcap t.1 t.2 _ z hz Z' hZ').1)
    (fun t z hz Z' hZ' i' hi' => (hXcap t.1 t.2 _ z hz Z' hZ').2 i' hi')
  refine ⟨?_, ?_⟩
  · filter_upwards [hcm] with ω hω hact
    have hA := hω hact
    set H := r.H0 ω with hHdef
    have hBH := hBM ω
    set Z := (r.st ω m).2 with hZdef
    set k := r.k₀ + m with hk
    set t := gridTime r.g k with htdef
    set t' := gridTime r.g (k + 1) with ht'def
    have hZg : Z ∈ respGuardSet' H r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k := hact.2
    obtain ⟨c1, c2, c3, -, c5⟩ := hgrid H hBH k Z hZg
    obtain ⟨htt, ht0, hv⟩ := ln_step r.g hγ.le k
    have hv0 : 0 ≤ Real.sqrt (r.g.stepVarN r.γ k) * r.x := by positivity
    obtain ⟨c1a, c1b⟩ := c1 Z (Metric.mem_closedBall_self hv0)
    obtain ⟨c5a, c5b⟩ := c5 Z (Metric.mem_closedBall_self le_rfl)
    have hH' := ln_ceil_pos hHc hHp i t'
    have hH := ln_ceil_pos hHc hHp i t
    have hHge' := ln_ceil_ge (Hc := Hc) hHp i t'
    have hΛ : (1 : ℝ) ≤ Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
    -- the Laplacians of the normalized row
    have hLX' : laplacianAt (rowX H r.E r.γ Hc Hp i j a t') Z =
        laplacianAt (fun Z => rowF (stateData' H r.E r.γ (Z, t')) j a) Z / ceilH Hc Hp i t' :=
      ln_lap_div (c1a.of_le (by norm_num)) _
    have hLX : laplacianAt (rowX H r.E r.γ Hc Hp i j a t) Z =
        laplacianAt (fun Z => rowF (stateData' H r.E r.γ (Z, t)) j a) Z / ceilH Hc Hp i t :=
      ln_lap_div (c5a.of_le (by norm_num)) _
    have hLF' : |laplacianAt (fun Z => rowF (stateData' H r.E r.γ (Z, t')) j a) Z| ≤
        Fintype.card (Site l) * Ng ^ AF :=
      (ln_lap_le _ _).trans (mul_le_mul_of_nonneg_left (c1b 2 (by simp)) (Nat.cast_nonneg _))
    have hLF : |laplacianAt (fun Z => rowF (stateData' H r.E r.γ (Z, t)) j a) Z| ≤
        Fintype.card (Site l) * Ng ^ AF :=
      (ln_lap_le _ _).trans (mul_le_mul_of_nonneg_left (c5b 2 (by simp)) (Nat.cast_nonneg _))
    have hL' : |laplacianAt (rowX H r.E r.γ Hc Hp i j a t') Z| ≤
        Fintype.card (Site l) * Ng ^ AF / Hc := by
      rw [hLX', abs_div, abs_of_pos hH']
      exact (div_le_div_of_nonneg_right hLF' hH'.le).trans
        (div_le_div_of_nonneg_left (by positivity) hHc hHge')
    have hLi : |laplacianAt (rowX H r.E r.γ Hc Hp i j a t') Z -
        laplacianAt (rowX H r.E r.γ Hc Hp i j a t) Z| ≤
        (t' - t) * (Ng ^ AF / Hc + Fintype.card (Site l) * Ng ^ AF / (100 * Hc)) := by
      rw [hLX', hLX]
      set L' := laplacianAt (fun Z => rowF (stateData' H r.E r.γ (Z, t')) j a) Z
      set L := laplacianAt (fun Z => rowF (stateData' H r.E r.γ (Z, t)) j a) Z
      have e : L' / ceilH Hc Hp i t' - L / ceilH Hc Hp i t =
          (L' - L) * (ceilH Hc Hp i t')⁻¹ +
            L * ((ceilH Hc Hp i t')⁻¹ - (ceilH Hc Hp i t)⁻¹) := by
        simp only [div_eq_mul_inv]
        ring
      rw [e]
      have hinv : |(ceilH Hc Hp i t')⁻¹| ≤ 1 / Hc := by
        rw [abs_of_pos (inv_pos.2 hH'), one_div]
        exact inv_anti₀ hHc hHge'
      have h1 : |(L' - L) * (ceilH Hc Hp i t')⁻¹| ≤ Ng ^ AF * (t' - t) * (1 / Hc) := by
        rw [abs_mul]
        exact mul_le_mul c3 hinv (abs_nonneg _) (by positivity)
      have h2 : |L * ((ceilH Hc Hp i t')⁻¹ - (ceilH Hc Hp i t)⁻¹)| ≤
          Fintype.card (Site l) * Ng ^ AF * ((t' - t) / (100 * Hc)) := by
        rw [abs_mul]
        exact mul_le_mul hLF (ln_inv_incr hHc hHp i htt) (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      ring
    -- the time part
    have hjc := (hcap H hBH k Z hZg) Z t (by rw [sub_self, norm_zero]; positivity)
      (by rw [sub_self, abs_zero]; positivity)
    have hdiff : DifferentiableAt ℝ (fun p => rowF (stateData' H r.E r.γ p) j a) (Z, t) :=
      hjc.1.differentiableAt (by norm_num)
    have hD : |deriv (fun s => rowF (stateData' H r.E r.γ (Z, s)) j a) t| ≤ Ng ^ AF :=
      (ln_time_deriv_le hdiff).trans ((hjc.2 1 (by simp)).trans hCV)
    have hfd : DifferentiableAt ℝ (fun s => rowF (stateData' H r.E r.γ (Z, s)) j a) t :=
      hdiff.comp t ((differentiableAt_const Z).prodMk differentiableAt_id)
    have hTB := lowNode_timeStep Hc Hp i (Ng ^ AF) t t'
      (fun s => rowF (stateData' H r.E r.γ (Z, s)) j a) hHc hHp htt hfd c2 hD
    have hβ0 : 0 ≤ remVar r.γ t := mul_nonneg hγ.le (Real.exp_pos _).le
    have hβ1 : remVar r.γ t ≤ 1 := by
      unfold remVar
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 ht0)
      nlinarith [Real.exp_pos (-t)]
    exact ln_step_alg hA hTB hv hβ0 hβ1 (sub_nonneg.2 htt) hL' hLi hΛ hN hHc
  · intro ω hact hbox
    have h := resp_step_pathwise r.g hγ.le (r.guard ω) hx0 r.k₀ r.z₀
      (K := Ng ^ AF / Hc)
      (fun k => rowX (r.H0 ω) r.E r.γ Hc Hp i j a (gridTime r.g k))
      (fun k => {Z | ContDiffAt ℝ 3 (rowX (r.H0 ω) r.E r.γ Hc Hp i j a (gridTime r.g k)) Z})
      (fun k => hUopen _) (fun k => (hUcd _).of_le (by norm_num)) m
      (fun z hz Z' hZ' => (hXcap (r.H0 ω) (hBM ω) _ z hz Z' hZ').1)
      (fun z hz Z' hZ' => (hXcap (r.H0 ω) (hBM ω) _ z hz Z' hZ').2 2 (by simp)) ω hact hbox
    refine h.trans_eq ?_
    ring

/-- Measurability along the run of §9.1.3: the normalized row stopped at `τ` and the
coefficients `∂_yX(t_{m+1}, Z_m)` on the active event are measurable for the past at `k₀ + m`. -/
theorem lowNode_measurable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ : 0 < r.γ) (hB : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (τ : GridSpace (Site l) n Ωs → ℕ) (hτ : r.IsStop τ)
    (Hc Hp i : ℝ) (j : ℕ) (a : Site l) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω =>
      rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (min m (τ ω))) (r.st ω (min m (τ ω))).2) ∧
    ∀ y, Measurable[gridPast (r.k₀ + m)]
      ({ω | frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω}.indicator fun ω =>
        fderiv ℝ (rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1))) (r.st ω m).2
          (Pi.single y 1)) := by
  classical
  obtain ⟨-, hν, -⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hrow := ln_rowF_meas (l := l) r.E r.γ hγ j a
  have hθ : Measurable[gridPast r.k₀] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    hB.1.subtype_mk
  have hθm : ∀ m', Measurable[gridPast (r.k₀ + m')] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) := fun m' =>
    hθ.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl
  have had := fun m' => ln_adapted r.g r.γ r.k₀ _ hθ
    (fun t k => respGuardSet' t.1 r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40
      r.g k)
    (fun k => stopRun_guard_measurable r.E r.γ hγ _ _ _ _ _ _ _ r.g k) r.x r.z₀ hz m'
  have hZ : ∀ m', Measurable[gridPast (r.k₀ + m')] fun ω => (r.st ω m').2 := fun m' =>
    (had m').1
  have hG : ∀ j', Measurable[gridPast (r.k₀ + j')] fun ω =>
      rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t j') (r.st ω j').2 := by
    intro j'
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j')
    exact (hrow.comp ((hθm j').prodMk ((hZ j').prodMk measurable_const))).div_const _
  constructor
  · -- the stopped row: a finite sum over the value of `min(m, τ)`
    have hle : ∀ i', MeasurableSet[gridPast (r.k₀ + m)] {ω | min m (τ ω) ≤ i'} := by
      intro i'
      by_cases h : i' < m
      · have e : {ω | min m (τ ω) ≤ i'} = {ω | τ ω ≤ i'} := by
          ext ω
          simp only [Set.mem_ofPred_eq, min_le_iff]
          omega
        rw [e]
        exact gridPast_mono (by omega) _ (hτ.1 i')
      · have e : {ω | min m (τ ω) ≤ i'} = Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, min_le_iff]
          omega
        rw [e]
        exact @MeasurableSet.univ _ (gridPast (r.k₀ + m))
    have hfib : ∀ j', MeasurableSet[gridPast (r.k₀ + m)] {ω | min m (τ ω) = j'} := by
      intro j'
      cases j' with
      | zero =>
        have e : {ω | min m (τ ω) = 0} = {ω | min m (τ ω) ≤ 0} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          omega
        rw [e]
        exact hle 0
      | succ i' =>
        have e : {ω | min m (τ ω) = i' + 1} =
            {ω | min m (τ ω) ≤ i' + 1} \ {ω | min m (τ ω) ≤ i'} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
          omega
        rw [e]
        exact (hle _).diff (hle _)
    have e : (fun ω => rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (min m (τ ω)))
        (r.st ω (min m (τ ω))).2) = fun ω => ∑ j' ∈ Finset.range (m + 1),
          {ω | min m (τ ω) = j'}.indicator
            (fun ω => rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t j') (r.st ω j').2) ω := by
      funext ω
      rw [Finset.sum_eq_single (min m (τ ω))]
      · exact (Set.indicator_of_mem (show ω ∈ {ω' | min m (τ ω') = min m (τ ω)} from rfl)
          (fun ω' => rowX (r.H0 ω') r.E r.γ Hc Hp i j a (r.t (min m (τ ω)))
            (r.st ω' (min m (τ ω))).2)).symm
      · intro b _ hb
        exact Set.indicator_of_notMem (show ω ∉ {ω | min m (τ ω) = b} from fun h => hb h.symm) _
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_left _ _))) h
    rw [e]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + m)
    refine Finset.measurable_sum _ fun j' hj' => ?_
    have hj'm : j' ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
    exact ((hG j').mono (gridPast_mono (by omega)) le_rfl).indicator (hfib j')
  · -- the coefficients: difference quotients on the root domain, `0` off it
    intro y
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + m)
    set A := {ω | frozenActive r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ m ω} with hAdef
    have hA : MeasurableSet A := (had m).2
    set S := {ω | rootField' (r.H0 ω) r.E r.γ ((r.st ω m).2, r.t (m + 1)) ≠ 0} with hSdef
    have hS : MeasurableSet S := by
      have hm := hν.comp ((hθm m).prodMk ((hZ m).prodMk (measurable_const (a := r.t (m + 1)))))
      exact hm (measurableSet_singleton 0).compl
    set e : Site l → ℝ := Pi.single y 1 with hedef
    set φ : ℕ → GridSpace (Site l) n Ωs → ℝ := fun n' => A.indicator (S.indicator fun ω =>
      ((n' : ℝ) + 1) * (rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1))
        ((r.st ω m).2 + (1 / ((n' : ℝ) + 1)) • e) -
          rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1)) (r.st ω m).2)) with hφdef
    have hφ : ∀ n', Measurable (φ n') := by
      intro n'
      have h1 : Measurable fun ω => rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1))
          ((r.st ω m).2 + (1 / ((n' : ℝ) + 1)) • e) :=
        (hrow.comp ((hθm m).prodMk (((hZ m).add_const _).prodMk measurable_const))).div_const _
      have h2 : Measurable fun ω => rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1))
          (r.st ω m).2 :=
        (hrow.comp ((hθm m).prodMk ((hZ m).prodMk measurable_const))).div_const _
      exact ((measurable_const.mul (h1.sub h2)).indicator hS).indicator hA
    refine measurable_of_tendsto_metrizable hφ (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hωA : ω ∈ A
    · simp only [hφdef, Set.indicator_of_mem hωA]
      set Z := (r.st ω m).2 with hZdef
      set X := rowX (r.H0 ω) r.E r.γ Hc Hp i j a (r.t (m + 1)) with hXdef
      by_cases hωS : ω ∈ S
      · simp only [Set.indicator_of_mem hωS]
        have hp : (Z, r.t (m + 1)) ∈ rootDomain' (r.H0 ω) r.E r.γ :=
          (ln_domain_iff _ _ _ _).2 hωS
        obtain ⟨-, hFz⟩ := ln_rowF_slices (hB.2 ω) hγ hp j a
        have hXd : DifferentiableAt ℝ X Z := by
          have h3 := hFz.div_const (ceilH Hc Hp i (r.t (m + 1)))
          rw [hXdef]
          exact h3.differentiableAt (by norm_num)
        have hline : HasDerivAt (fun u : ℝ => Z + u • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add Z
        have hd := hXd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
        have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
        have hu : Filter.Tendsto (fun n' : ℕ => 1 / ((n' : ℝ) + 1)) Filter.atTop
            (nhdsWithin 0 {0}ᶜ) :=
          tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
            Filter.Eventually.of_forall fun n' => by
              simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
              positivity⟩
        refine (hs.comp hu).congr fun n' => ?_
        simp only [Function.comp_apply, zero_add, zero_smul, add_zero, one_div, inv_inv,
          smul_eq_mul]
        rfl
      · simp only [Set.indicator_of_notMem hωS]
        have hp : (Z, r.t (m + 1)) ∉ rootDomain' (r.H0 ω) r.E r.γ := fun h =>
          hωS ((ln_domain_iff _ _ _ _).1 h)
        have hX0 : X Z = 0 := by
          simp only [hXdef, rowX, ln_rowF_off hp, zero_div]
        have hext : fderiv ℝ X Z = 0 := by
          rcases le_or_gt 0 (ceilH Hc Hp i (r.t (m + 1))) with hc | hc
          · have hmin : IsLocalMin X Z := Filter.Eventually.of_forall fun Z' => by
              rw [hX0]
              exact div_nonneg (ln_rowF_nonneg' _ _ hγ _ _ _) hc
            exact hmin.fderiv_eq_zero
          · have hmax : IsLocalMax X Z := Filter.Eventually.of_forall fun Z' => by
              rw [hX0]
              exact div_nonpos_of_nonneg_of_nonpos (ln_rowF_nonneg' _ _ hγ _ _ _) hc.le
            exact hmax.fderiv_eq_zero
        rw [hext]
        exact tendsto_const_nhds
    · simp only [hφdef, Set.indicator_of_notMem hωA]
      exact tendsto_const_nhds

end Anderson2D.Flow
