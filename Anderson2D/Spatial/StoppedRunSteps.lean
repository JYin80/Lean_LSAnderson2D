module

public import Anderson2D.Spatial.Stopped
public import Anderson2D.Spatial.EmpiricalLineRun

/-!
# The step data of (6.3) on the frozen process of a guard family

The entries of `𝓛 = Γ − T⁰` as functions of the state for `H₀ + diag Z`: symmetry, zero row sums
on every state, smoothness on the root domain, the drift `ℛ` and the noise coefficients of
(5.22) through the time derivative and the derivatives in the potential, their measurability
along the run, the cells of the smooth tests (5.26) against a comparable product grid, and the
numerical budgets of the second chaos and of the remainder in §6.2.4.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Spatial

/-! ### The entries of `𝓛` as functions of the state -/

section State

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- A real symmetric matrix is symmetric. -/
theorem stoppedRunSteps_transpose {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) :
    H0ᵀ = H0 := by
  ext x y
  rw [transpose_apply]
  have h := hH.1.apply x y
  apply Complex.ext
  · rw [← h]
    simp
  · rw [hH.2 y x, hH.2 x y]

omit [NeZero l] in
/-- The pencil of a state is the base part plus a diagonal. -/
theorem stoppedRunSteps_pencil (H0 : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ) (E β : ℝ)
    (ν : Site l → ℂ) :
    fieldPencil (respHam' H0 Z) E β ν = (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam']
    ring
  · simp [fieldPencil, respHam', h, one_apply_ne h]

/-- The resolvent of a state through the pencil. -/
theorem stoppedRunSteps_stateG (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) :
    stateG' H0 E γ p = ((H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * rootField' H0 E γ p x))⁻¹ := by
  rw [stateG', stoppedRunSteps_pencil]

/-- At a state of the root domain the root field is a gapped positive root. -/
theorem stoppedRunSteps_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) ∧
      ∃ q, 0 ≤ q ∧ q < 1 ∧ AnalyticGap (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) q := by
  obtain ⟨ν, q, hν⟩ := hp
  have he := (rootField_eq' hH hν hγ).2
  refine ⟨he ▸ hν.1, q, hν.2.1, hν.2.2.1, ?_⟩
  unfold stateG'
  rw [he]
  exact hν.2.2.2

/-- The resolvent of every state is symmetric. -/
theorem stoppedRunSteps_G_symm (H0 : Matrix (Site l) (Site l) ℂ) (hH : RealSym H0) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    stateG' H0 E γ p b a = stateG' H0 E γ p a b := by
  rw [stoppedRunSteps_stateG]
  set M := (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((p.1 x : ℝ) : ℂ) - (remVar γ p.2 : ℂ) * rootField' H0 E γ p x) with hM
  have hT : Mᵀ = M := by
    rw [hM, transpose_add, transpose_sub, transpose_smul, transpose_one, diagonal_transpose,
      stoppedRunSteps_transpose hH]
  have h := congrFun (congrFun (transpose_nonsing_inv M) a) b
  rw [hT, transpose_apply] at h
  exact h

/-- The entries of `𝓛` of every state are symmetric. -/
theorem stoppedRunSteps_lap_symm (H0 : Matrix (Site l) (Site l) ℂ) (hH : RealSym H0) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    (stateData' H0 E γ p).Lap b a = (stateData' H0 E γ p).Lap a b := by
  have hC : (stateData' H0 E γ p).C b a = (stateData' H0 E γ p).C a b := by
    simp only [RespData.C, of_apply]
    have h : (stateData' H0 E γ p).G b a = (stateData' H0 E γ p).G a b :=
      stoppedRunSteps_G_symm H0 hH E γ p a b
    rw [h]
    ring
  simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, RespData.T0, hC]
  by_cases h : a = b
  · subst h
    rfl
  · simp [h, Ne.symm h]

/-- On the root domain the imaginary parts of the root field are positive. -/
theorem stoppedRunSteps_y_pos {H : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H E γ) (a : Site l) :
    0 < (rootField' H E γ p a).im := by
  obtain ⟨q, hq⟩ := hp.choose_spec
  unfold rootField'
  rw [dite_eq_left hp]
  exact hq.1.2.2 a

/-- The rows of `𝓛` sum to zero at every state: by (5.9) on the root domain, and since the root
field and hence `𝓛` vanish off it. -/
theorem stoppedRunSteps_lap_rowsum {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (a : Site l) :
    ∑ b, (stateData' H0 E γ p).Lap a b = 0 := by
  by_cases hp : p ∈ rootDomain' H0 E γ
  · obtain ⟨hν, q, hq0, hq1, hgap⟩ := stoppedRunSteps_root hH hγ hp
    obtain ⟨-, -, -, -, -, hsum, hmass, -⟩ :=
      resp_markov (empiricalStep_herm hH p.1).1 (empiricalStep_herm hH p.1).2
        (stateData' H0 E γ p) (one_div_pos.mpr hγ) (mul_pos hγ (Real.exp_pos _)) hν rfl
        ⟨hq0, hq1⟩ hgap
    set d := stateData' H0 E γ p
    have ha := (hmass a).1.ne'
    have e : ∀ b, d.mass b * d.D a b = d.T0 a b / d.mass a := fun b => by
      have hb := (hmass b).1.ne'
      simp only [RespData.D, RespData.T0]
      field_simp
    have h1 : ∑ b, d.T0 a b = d.mass a := by
      have := hsum a
      simp only [e, ← Finset.sum_div] at this
      rw [div_eq_one_iff_eq ha] at this
      exact this
    simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, h1, sub_self]
  · have h0 : rootField' H0 E γ p = 0 := by
      unfold rootField'
      rw [dite_eq_right hp]
    have hy : ∀ x, (stateData' H0 E γ p).y x = 0 := fun x => by
      change (rootField' H0 E γ p x).im = 0
      rw [h0]
      rfl
    have hT : ∀ b, (stateData' H0 E γ p).T0 a b = 0 := fun b => by
      simp only [RespData.T0, RespData.C, of_apply, hy a, Real.sqrt_zero, Complex.ofReal_zero,
        mul_zero, zero_mul, norm_zero]
      norm_num
    have hm : (stateData' H0 E γ p).mass a = 0 := by
      simp only [RespData.mass, hy a]
      ring
    simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hT, hm, Finset.sum_const_zero, sub_self]

/-- The node data of a state have the same `𝓛`: `c_aD_abc_b = T⁰_ab`, also where a mass
vanishes. -/
theorem stoppedRunSteps_ofResp_lap (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) :
    (SpatialData.ofResp (stateData' H0 E γ p)).Lap = (stateData' H0 E γ p).Lap := by
  set d := stateData' H0 E γ p with hd
  have hm : d.m ≠ 0 := (one_div_pos.mpr hγ).ne'
  have hh : d.h ≠ 0 := by
    change remVar γ p.2 / (1 / γ) ≠ 0
    exact (div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.mpr hγ)).ne'
  have hC0 : ∀ a b, d.mass a = 0 → d.C a b = 0 := fun a b ha => by
    have hy : d.y a = 0 := by
      have := ha
      simp only [RespData.mass] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left hh)
    simp only [RespData.C, of_apply, hy, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_mul]
  have hC0' : ∀ a b, d.mass b = 0 → d.C a b = 0 := fun a b hb => by
    have hy : d.y b = 0 := by
      have := hb
      simp only [RespData.mass] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left hh)
    simp only [RespData.C, of_apply, hy, Real.sqrt_zero, Complex.ofReal_zero, mul_zero]
  ext a b
  simp only [SpatialData.Lap, SpatialData.ofResp, RespData.Lap, Matrix.sub_apply, of_apply,
    RespData.T0]
  congr 1
  by_cases ha : d.mass a = 0
  · rw [ha, hC0 a b ha]
    simp
  by_cases hb : d.mass b = 0
  · rw [hb, hC0' a b hb]
    simp
  simp only [RespData.D]
  field_simp

end State

/-! ### Smoothness on the root domain -/

section InverseSmooth

variable {l : ℕ} [NeZero l]

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The root field is smooth at a state of the root domain. -/
theorem stoppedRunSteps_rf_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    ContDiffAt ℝ 2 (rootField' H0 E γ) p := by
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  exact (hs.contDiffAt (ho.mem_nhds hp)).of_le (by exact WithTop.coe_le_coe.mpr le_top)

/-- The entries of the resolvent are smooth at a state of the root domain. -/
theorem stoppedRunSteps_G_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ rootDomain' H0 E γ) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => stateG' H0 E γ p' a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * rootField' H0 E γ p' x with hw
  have hν : ContDiffAt ℝ 2 (rootField' H0 E γ) p := stoppedRunSteps_rf_smooth hH hγ hp
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (contDiffAt_pi.1 hν x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) := by
    have := (stoppedRunSteps_root hH hγ hp).1.1
    rw [stoppedRunSteps_pencil] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => stateG' H0 E γ p' a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    simp [D, w, A, stoppedRunSteps_stateG, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end InverseSmooth

section Smooth

variable {l : ℕ} [NeZero l]

open ComplexConjugate

/-- The square root is smooth at a positive point. -/
theorem stoppedRunSteps_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  refine h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => ?_)
  change Real.sqrt y = Real.exp (Real.log y / 2)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- The entries of `𝓛` are smooth at a state of the root domain. -/
theorem stoppedRunSteps_lap_smooth {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ)
    (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').Lap a b) p := by
  have hy : ∀ x, 0 < (rootField' H0 E γ p x).im := fun x => stoppedRunSteps_y_pos hp x
  have hys : ∀ x, ContDiffAt ℝ 2 (fun p' => (rootField' H0 E γ p' x).im) p := fun x =>
    Complex.imCLM.contDiff.contDiffAt.comp p
      (contDiffAt_pi.1 (stoppedRunSteps_rf_smooth hH hγ hp) x)
  have hBs : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
  have hSs : ∀ x, ContDiffAt ℝ 2
      (fun p' => ((Real.sqrt (rootField' H0 E γ p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((stoppedRunSteps_sqrt_smooth (hy x)).comp p (hys x))
  have hC : ContDiffAt ℝ 2 (fun p' => (stateData' H0 E γ p').C a b) p :=
    ((hBs.mul (hSs a)).mul (stoppedRunSteps_G_smooth hH hγ hp a b)).mul (hSs b)
  have hfun : (fun p' => (stateData' H0 E γ p').Lap a b) = fun p' =>
      (if a = b then remVar γ p'.2 / (1 / γ) * (rootField' H0 E γ p' a).im ^ 2 else 0) -
        ‖(stateData' H0 E γ p').C a b‖ ^ 2 / (1 / γ) := by
    funext p'
    simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, RespData.T0]
    split_ifs with h
    · subst h
      rfl
    · rfl
  have hr : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => remVar γ p'.2 / (1 / γ)) p :=
    ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).div_const _).contDiffAt
  have hN : ContDiffAt ℝ 2 (fun p' => ‖(stateData' H0 E γ p').C a b‖ ^ 2 / (1 / γ)) p := by
    have h0 : ContDiffAt ℝ 2 (fun p' => ((stateData' H0 E γ p').C a b *
        conj ((stateData' H0 E γ p').C a b)).re) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p
        (hC.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hC))
    have he : (fun p' => ((stateData' H0 E γ p').C a b *
        conj ((stateData' H0 E γ p').C a b)).re) =
        fun p' => ‖(stateData' H0 E γ p').C a b‖ ^ 2 := funext fun p' => by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact (he ▸ h0).div_const _
  rw [hfun]
  split_ifs
  · exact (hr.mul ((hys a).pow 2)).sub hN
  · exact contDiffAt_const.sub hN

/-- In the potential at a fixed time, `𝓛_ab` is `C²` near a state of the root domain. -/
theorem stoppedRunSteps_lap_smoothZ {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ} (hp : (Z, s) ∈ rootDomain' H0 E γ)
    (a b : Site l) :
    ContDiffAt ℝ 2 (fun Z' => (stateData' H0 E γ (Z', s)).Lap a b) Z :=
  (stoppedRunSteps_lap_smooth hH hγ hp a b).comp Z
    (contDiff_id.prodMk contDiff_const).contDiffAt

/-- In time at a fixed potential, `𝓛_ab` is differentiable at a state of the root domain. -/
theorem stoppedRunSteps_lap_diffS {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ} (hp : (Z, s) ∈ rootDomain' H0 E γ)
    (a b : Site l) :
    DifferentiableAt ℝ (fun s' => (stateData' H0 E γ (Z, s')).Lap a b) s :=
  ((stoppedRunSteps_lap_smooth hH hγ hp a b).differentiableAt (by norm_num)).comp s
    ((differentiable_const _).prodMk differentiable_id).differentiableAt

end Smooth

/-! ### The drift and the noise coefficients through derivatives -/

section Gen

variable {l : ℕ} [NeZero l]

/-- At a state of the root domain the drift error of (5.22) is
`ℛ_ab = ∂_s𝓛_ab + (β/2)Δ_Z𝓛_ab + (𝓛Γ⁻¹𝓛)_ab`. -/
theorem stoppedRunSteps_res_eq {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} (hH : RealSym H0)
    (hγ : 0 < γ) {Z : Site l → ℝ} {s : ℝ} (hp : (Z, s) ∈ rootDomain' H0 E γ) (a b : Site l) :
    stateRes' H0 E γ (Z, s) a b =
      deriv (fun s' => (stateData' H0 E γ (Z, s')).Lap a b) s +
        remVar γ s / 2 * laplacianAt (fun Z' => (stateData' H0 E γ (Z', s)).Lap a b) Z +
        ((stateData' H0 E γ (Z, s)).Lap *
          diagonal (fun x => 1 / (stateData' H0 E γ (Z, s)).mass x) *
          (stateData' H0 E γ (Z, s)).Lap) a b := by
  have hZ := stoppedRunSteps_lap_smoothZ hH hγ hp a b
  have hs := stoppedRunSteps_lap_diffS hH hγ hp a b
  have hZc : ContDiffAt ℝ 2 (fun Z' => (((stateData' H0 E γ (Z', s)).Lap a b : ℝ) : ℂ)) Z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp Z hZ
  have hsc : DifferentiableAt ℝ (fun s' => (((stateData' H0 E γ (Z, s')).Lap a b : ℝ) : ℂ)) s :=
    Complex.ofRealCLM.differentiableAt.comp s hs
  have h1 := empiricalStep_deriv_clm Complex.reCLM hsc
  have h2 : ∀ y : Site l, iteratedFDeriv ℝ 2 (fun Z' => (stateData' H0 E γ (Z', s)).Lap a b) Z
      (fun _ => Pi.single y 1) = (iteratedFDeriv ℝ 2
        (fun Z' => (((stateData' H0 E γ (Z', s)).Lap a b : ℝ) : ℂ)) Z
          (fun _ => Pi.single y 1)).re := fun y =>
    empiricalStep_iter_clm Complex.reCLM hZc _
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h1 h2
  have key : stateRes' H0 E γ (Z, s) a b =
      (deriv (fun s' => (((stateData' H0 E γ (Z, s')).Lap a b : ℝ) : ℂ)) s).re +
        remVar γ s / 2 * (∑ y, (iteratedFDeriv ℝ 2
          (fun Z' => (((stateData' H0 E γ (Z', s)).Lap a b : ℝ) : ℂ)) Z
            (fun _ => Pi.single y 1)).re) +
        ((stateData' H0 E γ (Z, s)).Lap *
          diagonal (fun x => 1 / (stateData' H0 E γ (Z, s)).mass x) *
          (stateData' H0 E γ (Z, s)).Lap) a b := by
    unfold stateRes' gen
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
  have h3 : laplacianAt (fun Z' => (stateData' H0 E γ (Z', s)).Lap a b) Z =
      ∑ y, (iteratedFDeriv ℝ 2
        (fun Z' => (((stateData' H0 E γ (Z', s)).Lap a b : ℝ) : ℂ)) Z
          (fun _ => Pi.single y 1)).re :=
    Finset.sum_congr rfl fun y _ => by convert h2 y
  rw [key, h1, h3]

/-- Where `𝓛_ab(·, s)` is differentiable at `Z`, the noise coefficient of (5.22) is
`d𝒩(y)_ab = √β ∂_{Z_y}𝓛_ab`. -/
theorem stoppedRunSteps_dn_eq {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {Z : Site l → ℝ}
    {s : ℝ} {a b : Site l}
    (hd : DifferentiableAt ℝ (fun Z' => (stateData' H0 E γ (Z', s)).Lap a b) Z) (y : Site l) :
    stateDN' H0 E γ (Z, s) y a b = Real.sqrt (remVar γ s) *
      fderiv ℝ (fun Z' => (stateData' H0 E γ (Z', s)).Lap a b) Z (Pi.single y 1) := by
  have hdc : DifferentiableAt ℝ (fun Z' => (((stateData' H0 E γ (Z', s)).Lap a b : ℝ) : ℂ)) Z :=
    Complex.ofRealCLM.differentiableAt.comp Z hd
  have h := empiricalStep_fderiv_clm Complex.reCLM hdc (Pi.single y 1)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  unfold stateDN' noiseCoef
  rw [Complex.re_ofReal_mul, h]

/-- The lower limit of the forward difference quotients of `φ` at `s`. -/
def stoppedRunSteps_dt (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Filter.liminf (fun i : ℕ => ((i : ℝ) + 1) * (φ (s + 1 / ((i : ℝ) + 1)) - φ s)) Filter.atTop

/-- Where `φ` is differentiable, the lower limit of the forward difference quotients is the
derivative. -/
theorem stoppedRunSteps_dt_eq {φ : ℝ → ℝ} {s : ℝ} (hd : DifferentiableAt ℝ φ s) :
    stoppedRunSteps_dt φ s = deriv φ s := by
  have h2 := hd.hasDerivAt.tendsto_slope_zero
  have h3 : Filter.Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) Filter.atTop
      (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun i =>
        (show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity).ne'⟩
  have h4 := h2.comp h3
  unfold stoppedRunSteps_dt
  refine Filter.Tendsto.liminf_eq (h4.congr fun i => ?_)
  simp only [Function.comp_apply, one_div, inv_inv, smul_eq_mul]

/-- The forward difference quotients of a parametrized family that is measurable at each time
have a measurable lower limit. -/
theorem stoppedRunSteps_dt_meas {Θ : Type*} [MeasurableSpace Θ] (F : Θ → ℝ → ℝ) (s : ℝ)
    (hF : ∀ t, Measurable fun θ => F θ t) :
    Measurable fun θ => stoppedRunSteps_dt (F θ) s := by
  unfold stoppedRunSteps_dt
  exact Measurable.liminf fun i => measurable_const.mul ((hF _).sub (hF _))

/-- Where `f` is `C²`, the iterated lower limit of the difference quotients in the direction
`e_y` is the second derivative `∂²_{yy}f`. -/
theorem stoppedRunSteps_pd2_eq {f : (Site l → ℝ) → ℝ} {Z : Site l → ℝ} (hf : ContDiffAt ℝ 2 f Z)
    (y : Site l) :
    empiricalStep_pd (fun Z' => empiricalStep_pd f Z' y) Z y =
      iteratedFDeriv ℝ 2 f Z (fun _ => Pi.single y 1) := by
  set e : Site l → ℝ := Pi.single y 1 with he
  have hev : ∀ᶠ Z' in nhds Z, DifferentiableAt ℝ f Z' :=
    (hf.eventually (by simp)).mono fun Z' h => h.differentiableAt (by norm_num)
  have hgh : ∀ᶠ Z' in nhds Z, empiricalStep_pd f Z' y = fderiv ℝ f Z' e :=
    hev.mono fun Z' h => empiricalStep_pd_eq h y
  have hdd : DifferentiableAt ℝ (fderiv ℝ f) Z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hh : HasFDerivAt (fun Z' => fderiv ℝ f Z' e) ((fderiv ℝ (fderiv ℝ f) Z).flip e) Z := by
    have := hdd.hasFDerivAt.clm_apply (hasFDerivAt_const e Z)
    simpa using this
  have htend : Filter.Tendsto (fun i : ℕ => Z + (1 / ((i : ℝ) + 1)) • e) Filter.atTop
      (nhds Z) := by
    have h0 : Filter.Tendsto (fun i : ℕ => (1 / ((i : ℝ) + 1)) • e) Filter.atTop
        (nhds ((0 : ℝ) • e)) := (tendsto_one_div_add_atTop_nhds_zero_nat).smul_const e
    simpa using h0.const_add Z
  have hseq : ∀ᶠ i : ℕ in Filter.atTop,
      ((i : ℝ) + 1) * (empiricalStep_pd f (Z + (1 / ((i : ℝ) + 1)) • e) y -
          empiricalStep_pd f Z y) =
        ((i : ℝ) + 1) * (fderiv ℝ f (Z + (1 / ((i : ℝ) + 1)) • e) e - fderiv ℝ f Z e) := by
    filter_upwards [htend.eventually hgh] with i hi
    rw [hi, hgh.self_of_nhds]
  have h1 : empiricalStep_pd (fun Z' => empiricalStep_pd f Z' y) Z y =
      empiricalStep_pd (fun Z' => fderiv ℝ f Z' e) Z y := by
    unfold empiricalStep_pd
    exact Filter.liminf_congr hseq
  rw [h1, empiricalStep_pd_eq hh.differentiableAt y, hh.fderiv, iteratedFDeriv_two_apply]
  rfl

end Gen


/-! ### Measurability of the state data -/

section Meas

variable {l : ℕ} [NeZero l]

/-- At a fixed time the masses, the entries of `𝓛` and the density `D` of the state are jointly
Borel in the real symmetric base and the potential. -/
theorem stoppedRunSteps_data_meas {E γ : ℝ} (hγ : 0 < γ) (s : ℝ) (a b : Site l) :
    Measurable (fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        (stateData' p.1.val E γ (p.2, s)).mass a) ∧
      Measurable (fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        (stateData' p.1.val E γ (p.2, s)).Lap a b) ∧
      Measurable (fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        (stateData' p.1.val E γ (p.2, s)).D a b) := by
  obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hφ : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      (p.1, (p.2, s)) := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hν : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      rootField' p.1.val E γ (p.2, s) := by
    have h := hroot.comp hφ
    exact h
  have hGm : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      stateG' p.1.val E γ (p.2, s) := by
    have h := hG.comp hφ
    exact h
  have hy : ∀ x, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => (rootField' p.1.val E γ (p.2, s) x).im := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hmass : ∀ x, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => (stateData' p.1.val E γ (p.2, s)).mass x := fun x => by
    change Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      remVar γ s / (1 / γ) * (rootField' p.1.val E γ (p.2, s) x).im ^ 2
    exact ((hy x).pow_const 2).const_mul _
  have hC : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      ‖(stateData' p.1.val E γ (p.2, s)).C a b‖ := by
    change Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      ‖((remVar γ s : ℝ) : ℂ) * ((Real.sqrt (rootField' p.1.val E γ (p.2, s) a).im : ℝ) : ℂ) *
        stateG' p.1.val E γ (p.2, s) a b *
          ((Real.sqrt (rootField' p.1.val E γ (p.2, s) b).im : ℝ) : ℂ)‖
    have h1 : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        stateG' p.1.val E γ (p.2, s) a b :=
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hGm)
    have hs : ∀ x, Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        (Site l → ℝ) => ((Real.sqrt (rootField' p.1.val E γ (p.2, s) x).im : ℝ) : ℂ) := fun x =>
      Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (hy x))
    exact (((measurable_const.mul (hs a)).mul h1).mul (hs b)).norm
  refine ⟨hmass a, ?_, ?_⟩
  · have e : (fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        (stateData' p.1.val E γ (p.2, s)).Lap a b) = fun p =>
        (if a = b then (stateData' p.1.val E γ (p.2, s)).mass a else 0) -
          ‖(stateData' p.1.val E γ (p.2, s)).C a b‖ ^ 2 / (1 / γ) := by
      funext p
      simp only [RespData.Lap, Matrix.sub_apply, diagonal_apply, of_apply, RespData.T0]
      rfl
    have hif : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        if a = b then (stateData' p.1.val E γ (p.2, s)).mass a else 0 := by
      by_cases hab : a = b
      · simp only [hab, ite_true]
        exact hmass b
      · simp only [hab, ite_false]
        exact measurable_const
    rw [e]
    exact hif.sub ((hC.pow_const 2).div_const _)
  · change Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      ‖(stateData' p.1.val E γ (p.2, s)).C a b‖ ^ 2 /
        (1 / γ * (stateData' p.1.val E γ (p.2, s)).mass a *
          (stateData' p.1.val E γ (p.2, s)).mass b)
    exact (hC.pow_const 2).div ((measurable_const.mul (hmass a)).mul (hmass b))

/-- At a fixed time the drift `ℛ_ab` agrees on the root domain with a jointly Borel function of
the real symmetric base and the potential. -/
theorem stoppedRunSteps_res_meas {E γ : ℝ} (hγ : 0 < γ) (s : ℝ) (a b : Site l) :
    ∃ R : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) → ℝ, Measurable R ∧
      ∀ p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ),
        (p.2, s) ∈ rootDomain' p.1.val E γ → stateRes' p.1.val E γ (p.2, s) a b = R p := by
  classical
  refine ⟨fun p => stoppedRunSteps_dt (fun t => (stateData' p.1.val E γ (p.2, t)).Lap a b) s +
      remVar γ s / 2 * (∑ y, empiricalStep_pd
        (fun Z' => empiricalStep_pd (fun Z'' => (stateData' p.1.val E γ (Z'', s)).Lap a b) Z' y)
        p.2 y) +
      ∑ x, (stateData' p.1.val E γ (p.2, s)).Lap a x *
        (1 / (stateData' p.1.val E γ (p.2, s)).mass x) * (stateData' p.1.val E γ (p.2, s)).Lap x b,
      ?_, ?_⟩
  · refine Measurable.add (Measurable.add ?_ ?_) ?_
    · exact stoppedRunSteps_dt_meas
        (fun (p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ)) t =>
          (stateData' p.1.val E γ (p.2, t)).Lap a b) s fun t =>
        (stoppedRunSteps_data_meas hγ t a b).2.1
    · refine measurable_const.mul (Finset.measurable_sum _ fun y _ => ?_)
      have h1 := empiricalStep_pd_meas
        (fun (θ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) Z'' =>
          (stateData' θ.val E γ (Z'', s)).Lap a b) (stoppedRunSteps_data_meas hγ s a b).2.1 y
      have h2 := empiricalStep_pd_meas
        (fun (θ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) Z' =>
          empiricalStep_pd (fun Z'' => (stateData' θ.val E γ (Z'', s)).Lap a b) Z' y) h1 y
      exact h2
    · refine Finset.measurable_sum _ fun x _ => ?_
      exact (((stoppedRunSteps_data_meas hγ s a x).2.1.mul
        (((stoppedRunSteps_data_meas hγ s x x).1).const_div 1)).mul
          (stoppedRunSteps_data_meas hγ s x b).2.1)
  · intro p hp
    change _ = stoppedRunSteps_dt (fun t => (stateData' p.1.val E γ (p.2, t)).Lap a b) s +
      remVar γ s / 2 * (∑ y, empiricalStep_pd
        (fun Z' => empiricalStep_pd (fun Z'' => (stateData' p.1.val E γ (Z'', s)).Lap a b) Z' y)
        p.2 y) +
      ∑ x, (stateData' p.1.val E γ (p.2, s)).Lap a x *
        (1 / (stateData' p.1.val E γ (p.2, s)).mass x) * (stateData' p.1.val E γ (p.2, s)).Lap x b
    rw [stoppedRunSteps_res_eq p.1.property hγ hp a b,
      stoppedRunSteps_dt_eq (stoppedRunSteps_lap_diffS p.1.property hγ hp a b)]
    have hZ := stoppedRunSteps_lap_smoothZ p.1.property hγ hp a b
    have h2 : laplacianAt (fun Z' => (stateData' p.1.val E γ (Z', s)).Lap a b) p.2 =
        ∑ y, empiricalStep_pd
          (fun Z' => empiricalStep_pd (fun Z'' => (stateData' p.1.val E γ (Z'', s)).Lap a b) Z' y)
          p.2 y :=
      Finset.sum_congr rfl fun y _ => by rw [stoppedRunSteps_pd2_eq hZ y]; convert rfl
    rw [h2]
    congr 1
    simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

end Meas

/-! ### Cells of the smooth tests against a comparable grid -/

section Cells

variable {l : ℕ} [NeZero l]

/-- The integer parts `⌊uk/l⌋` over an interval `[p, q)` take at most `(q − p)k/l + 2` values. -/
theorem stoppedRunSteps_ico_card (p q k : ℕ) (hpq : p ≤ q) :
    (((Finset.Ico p q).image fun u => u * k / l).card : ℝ) ≤
      ((q - p : ℕ) : ℝ) * k / l + 2 := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hsub : (Finset.Ico p q).image (fun u => u * k / l) ⊆ Finset.Icc (p * k / l) (q * k / l) := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hu
    exact Finset.mem_Icc.2 ⟨Nat.div_le_div_right (Nat.mul_le_mul_right k h1),
      Nat.div_le_div_right (Nat.mul_le_mul_right k h2.le)⟩
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
  rw [Nat.card_Icc]
  have hle : p * k / l ≤ q * k / l + 1 :=
    (Nat.div_le_div_right (Nat.mul_le_mul_right k hpq)).trans (Nat.le_succ _)
  rw [Nat.cast_sub hle]
  push_cast
  have h1 : ((q * k / l : ℕ) : ℝ) ≤ ((q * k : ℕ) : ℝ) / l := Nat.cast_div_le
  have h2 : ((p * k : ℕ) : ℝ) / l - 1 ≤ ((p * k / l : ℕ) : ℝ) := by
    have hm := Nat.div_add_mod (p * k) l
    have hlt := Nat.mod_lt (p * k) (Nat.pos_of_ne_zero (NeZero.ne l))
    have e : ((p * k : ℕ) : ℝ) = l * ((p * k / l : ℕ) : ℝ) + ((p * k % l : ℕ) : ℝ) := by
      exact_mod_cast hm.symm
    have hlt' : ((p * k % l : ℕ) : ℝ) < l := by exact_mod_cast hlt
    rw [e, add_div, mul_div_cancel_left₀ _ hl.ne']
    have : ((p * k % l : ℕ) : ℝ) / l < 1 := (div_lt_one hl).2 hlt'
    linarith
  have e3 : ((q - p : ℕ) : ℝ) * k / l = ((q * k : ℕ) : ℝ) / l - ((p * k : ℕ) : ℝ) / l := by
    rw [Nat.cast_sub hpq]
    push_cast
    ring
  rw [e3]
  linarith

/-- An arc `{a, a + 1, …, a + len − 1}` of `ℤ/l`, `len ≤ l`, meets at most `2len·k/l + 4` of the
`k` intervals `{t : ⌊t k/l⌋ = r}`. -/
theorem stoppedRunSteps_arc_card (a : ZMod l) (len k : ℕ) (hlen : len ≤ l) :
    ((((Finset.univ : Finset (ZMod l)).filter fun t => (t - a).val < len).image
        fun t => t.val * k / l).card : ℝ) ≤ 2 * ((len : ℝ) * k / l) + 4 := by
  have hlpos := Nat.pos_of_ne_zero (NeZero.ne l)
  set A := a.val with hA
  have hA' : A < l := ZMod.val_lt a
  have hsub : (((Finset.univ : Finset (ZMod l)).filter fun t => (t - a).val < len).image
        fun t => t.val * k / l) ⊆
      ((Finset.Ico A (A + len)).image fun u => u * k / l) ∪
        ((Finset.Ico 0 (A + len - l)).image fun u => u * k / l) := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
    have hd : (t - a).val < len := (Finset.mem_filter.1 ht).2
    have he : t.val = ((t - a).val + A) % l := by
      rw [hA, ← ZMod.val_add, sub_add_cancel]
    by_cases hw : (t - a).val + A < l
    · rw [Nat.mod_eq_of_lt hw] at he
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨t.val, Finset.mem_Ico.2 ⟨?_, ?_⟩, rfl⟩)
      · omega
      · omega
    · have h2 : (t - a).val + A - l < l := by omega
      rw [Nat.mod_eq_sub_mod (not_lt.1 hw), Nat.mod_eq_of_lt h2] at he
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨t.val, Finset.mem_Ico.2 ⟨?_, ?_⟩, rfl⟩)
      · omega
      · omega
  refine (Nat.cast_le.2 ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))).trans ?_
  push_cast
  have h1 := stoppedRunSteps_ico_card (l := l) A (A + len) k (Nat.le_add_right _ _)
  have h2 := stoppedRunSteps_ico_card (l := l) 0 (A + len - l) k (Nat.zero_le _)
  have e1 : A + len - A = len := by omega
  rw [e1] at h1
  have hl : (0 : ℝ) < l := by exact_mod_cast hlpos
  have h3 : ((A + len - l - 0 : ℕ) : ℝ) * k / l ≤ (len : ℝ) * k / l := by
    gcongr
    omega
  linarith

/-- A cell of a product grid comparable to `ℓ` meets at most `(2κ₊ + 4)²` of the cells of
`respCell k` when `kℓ ≤ L`. -/
theorem stoppedRunSteps_cell_card (G : CellGrid l) {κm κp ℓ : ℝ} (hG : G.Comparable κm κp ℓ)
    (hκp : 0 ≤ κp) (k : ℕ) (hk : (k : ℝ) * ℓ ≤ l) (I : Fin G.k₁ × Fin G.k₂) :
    ((((Finset.univ : Finset (Site l)).filter fun x => G.cell x = I).image
        (respCell k)).card : ℝ) ≤ (2 * κp + 4) ^ 2 := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have h1d : ∀ {k' : ℕ} (cz : ZMod l → Fin k'), ArcComparable cz κm κp ℓ → ∀ i : Fin k',
      ((((Finset.univ : Finset (ZMod l)).filter fun t => cz t = i).image
        fun t => t.val * k / l).card : ℝ) ≤ 2 * κp + 4 := by
    intro k' cz hcz i
    obtain ⟨a, len, -, hlen, hiff, -, hlenκ⟩ := hcz i
    have e : ((Finset.univ : Finset (ZMod l)).filter fun t => cz t = i) =
        (Finset.univ : Finset (ZMod l)).filter fun t => (t - a).val < len := by
      ext t
      simp [hiff]
    rw [e]
    refine (stoppedRunSteps_arc_card a len k hlen).trans ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (len : ℝ) * k / l ≤ κp := by
      rw [div_le_iff₀ hl]
      calc (len : ℝ) * k ≤ κp * ℓ * k := mul_le_mul_of_nonneg_right hlenκ hk0
        _ = κp * (k * ℓ) := by ring
        _ ≤ κp * l := mul_le_mul_of_nonneg_left hk hκp
    linarith
  have hsub : (((Finset.univ : Finset (Site l)).filter fun x => G.cell x = I).image
        (respCell k)) ⊆
      (((Finset.univ : Finset (ZMod l)).filter fun t => G.cx t = I.1).image
        fun t => t.val * k / l) ×ˢ
      (((Finset.univ : Finset (ZMod l)).filter fun t => G.cy t = I.2).image
        fun t => t.val * k / l) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
    have hc := (Finset.mem_filter.1 hx).2
    simp only [CellGrid.cell, Prod.ext_iff] at hc
    refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨x.1, by simp [hc.1], rfl⟩,
      Finset.mem_image.2 ⟨x.2, by simp [hc.2], rfl⟩⟩
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
  rw [Finset.card_product, Nat.cast_mul, sq]
  exact mul_le_mul (h1d G.cx hG.1 I.1) (h1d G.cy hG.2 I.2) (Nat.cast_nonneg _) (by linarith)

/-- Moving cell numbers from a product grid to a coarser cell map: if each cell `I` of `G` meets
at most `M` cells of `rc`, cell numbers `α ≥ 0` on `G` give cell numbers `α' ≥ 0` on `rc` with
`α(I_x) ≤ α'(rc x)` and `Σα'² ≤ MΣα²`. -/
theorem stoppedRunSteps_cells (G : CellGrid l) (rc : Site l → ℕ × ℕ) {M : ℝ}
    (hM : ∀ I, ((((Finset.univ : Finset (Site l)).filter fun x => G.cell x = I).image
      rc).card : ℝ) ≤ M) (α : Fin G.k₁ × Fin G.k₂ → ℝ) :
    ∃ α' : ℕ × ℕ → ℝ, (∀ i, 0 ≤ α' i) ∧ (∀ x, |α (G.cell x)| ≤ α' (rc x)) ∧
      ∑ i ∈ Finset.univ.image rc, α' i ^ 2 ≤ M * ∑ I, α I ^ 2 := by
  classical
  set S : ℕ × ℕ → Finset (Fin G.k₁ × Fin G.k₂) := fun i =>
    ((Finset.univ : Finset (Site l)).filter fun x => rc x = i).image G.cell with hS
  refine ⟨fun i => Real.sqrt (∑ I ∈ S i, α I ^ 2), fun i => Real.sqrt_nonneg _, fun x => ?_, ?_⟩
  · rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hmem : G.cell x ∈ S (rc x) := Finset.mem_image.2 ⟨x, by simp, rfl⟩
    exact Finset.single_le_sum (f := fun I => α I ^ 2) (fun _ _ => sq_nonneg _) hmem
  · simp only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [Finset.sum_comm' (t' := Finset.univ)
      (s' := fun I => ((Finset.univ : Finset (Site l)).filter fun x => G.cell x = I).image rc)]
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (hM I) (sq_nonneg _)).trans_eq (mul_comm _ _)
    · intro i I
      simp only [hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        aesop
      · intro h
        aesop

end Cells

/-! ### One frozen step of an entry of `𝓛` -/

section Step

variable {l : ℕ} [NeZero l]

/-- One frozen Gaussian step of an entry `F(s, ·)` of `𝓛` from a node at time `s` to the next at
time `s'`, with derivatives of orders 1–3 at most `K` on the step ball at time `s'` and the time
increment of the gradient at most `K(s' − s)`: the increment minus its linear part
`1_box√v ∂F(s, Z)·w` is at most `K(vx² + √v xΔ)` at every draw, the linear part has Gaussian mean
`0`, and the Gaussian mean of the increment is `(v/2)ΔF(s', Z)` up to `K · taylorErr`. -/
theorem stoppedRunSteps_step {F : ℝ → (Site l → ℝ) → ℝ} {Z : Site l → ℝ} {s s' v x K : ℝ}
    (hv : 0 ≤ v) (hx : 1 ≤ x) (hFm : Measurable (F s'))
    (hcap : ∀ Z' ∈ Metric.closedBall Z (Real.sqrt v * x), ContDiffAt ℝ 3 (F s') Z' ∧
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (F s') Z'‖ ≤ K)
    (hgrad : ‖fderiv ℝ (F s') Z - fderiv ℝ (F s) Z‖ ≤ K * (s' - s)) :
    (∀ w, |F s' (empiricalStep_st v x Z w) - F s' Z -
        boxInd x w * Real.sqrt v * ∑ y, w y * fderiv ℝ (F s) Z (Pi.single y 1)| ≤
      K * (v * x ^ 2 + Real.sqrt v * x * (s' - s))) ∧
    ∫ w, (F s' (empiricalStep_st v x Z w) - F s' Z -
        boxInd x w * Real.sqrt v * ∑ y, w y * fderiv ℝ (F s) Z (Pi.single y 1)) ∂stdGauss (Site l) =
      (∫ w, F s' (empiricalStep_st v x Z w) ∂stdGauss (Site l)) - F s' Z ∧
    |(∫ w, F s' (empiricalStep_st v x Z w) ∂stdGauss (Site l)) - F s' Z -
        v / 2 * laplacianAt (F s') Z| ≤ K * taylorErr (Fintype.card (Site l)) v x := by
  classical
  have hprob : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have hx0 : 0 ≤ x := by linarith
  set r := Real.sqrt v * x with hr
  have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg v) hx0
  have hZb : Z ∈ Metric.closedBall Z r := Metric.mem_closedBall_self hr0
  have hK : 0 ≤ K := (norm_nonneg _).trans ((hcap Z hZb).2 1 (by simp))
  have hΔK : 0 ≤ K * (s' - s) := (norm_nonneg _).trans hgrad
  have hst : ∀ w, empiricalStep_st v x Z w ∈ Metric.closedBall Z r := fun w =>
    empiricalStep_st_mem v hx0 Z w
  -- the bound at every draw
  have hbd : ∀ w, |F s' (empiricalStep_st v x Z w) - F s' Z -
      boxInd x w * Real.sqrt v * ∑ y, w y * fderiv ℝ (F s) Z (Pi.single y 1)| ≤
      K * (v * x ^ 2 + Real.sqrt v * x * (s' - s)) := by
    intro w
    by_cases hw : w ∈ gaussFreezeSet x
    · have hstw : empiricalStep_st v x Z w = Z + Real.sqrt v • w := by
        unfold empiricalStep_st
        rw [ite_eq_left hw]
      have hb : boxInd x w = 1 := ite_eq_left hw
      have hwn : ‖w‖ ≤ x := (pi_norm_le_iff_of_nonneg hx0).2 fun y => by
        rw [Real.norm_eq_abs]
        exact hw y
      have hsum : ∀ (L : (Site l → ℝ) →L[ℝ] ℝ), ∑ y, w y * L (Pi.single y 1) = L w := fun L => by
        rw [empiricalStep_clm_apply L w]
        exact Finset.sum_congr rfl fun y _ => mul_comm _ _
      have hm := (empiricalStep_mvt hcap (hst w)).2.2
      rw [hstw, add_sub_cancel_left] at hm
      rw [hstw, hb, one_mul, hsum]
      have hnorm : ‖Real.sqrt v • w‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
        exact mul_le_mul_of_nonneg_left hwn (Real.sqrt_nonneg v)
      have e : F s' (Z + Real.sqrt v • w) - F s' Z - Real.sqrt v * fderiv ℝ (F s) Z w =
          (F s' (Z + Real.sqrt v • w) - F s' Z - fderiv ℝ (F s') Z (Real.sqrt v • w)) +
            Real.sqrt v * (fderiv ℝ (F s') Z - fderiv ℝ (F s) Z) w := by
        rw [map_smul, smul_eq_mul, sub_apply]
        ring
      rw [e]
      have h2 : |Real.sqrt v * (fderiv ℝ (F s') Z - fderiv ℝ (F s) Z) w| ≤
          Real.sqrt v * (K * (s' - s) * x) := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg v)
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ (F s') Z - fderiv ℝ (F s) Z).le_opNorm w).trans
          (mul_le_mul hgrad hwn (norm_nonneg _) hΔK)
      have h1 : |F s' (Z + Real.sqrt v • w) - F s' Z - fderiv ℝ (F s') Z (Real.sqrt v • w)| ≤
          K * r * r := hm.trans (mul_le_mul_of_nonneg_left hnorm (mul_nonneg hK hr0))
      have hrr : r * r = v * x ^ 2 := by
        rw [hr, mul_mul_mul_comm, Real.mul_self_sqrt hv, sq]
      calc _ ≤ |F s' (Z + Real.sqrt v • w) - F s' Z - fderiv ℝ (F s') Z (Real.sqrt v • w)| +
            |Real.sqrt v * (fderiv ℝ (F s') Z - fderiv ℝ (F s) Z) w| := abs_add_le _ _
        _ ≤ K * r * r + Real.sqrt v * (K * (s' - s) * x) := add_le_add h1 h2
        _ = K * (v * x ^ 2 + Real.sqrt v * x * (s' - s)) := by rw [mul_assoc, hrr]; ring
    · have hstw : empiricalStep_st v x Z w = Z := by
        unfold empiricalStep_st
        rw [ite_eq_right hw]
      have hb : boxInd x w = 0 := ite_eq_right hw
      rw [hstw, hb, sub_self, zero_mul, zero_mul, sub_zero, abs_zero]
      have : 0 ≤ Real.sqrt v * x * (K * (s' - s)) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg v) hx0) hΔK
      nlinarith [mul_nonneg hK (mul_nonneg hv (sq_nonneg x))]
  refine ⟨hbd, ?_, ?_⟩
  · -- the linear part has mean zero
    have hFst : Measurable fun w => F s' (empiricalStep_st v x Z w) :=
      hFm.comp (empiricalStep_st_meas v x Z)
    have hFint : Integrable (fun w => F s' (empiricalStep_st v x Z w)) (stdGauss (Site l)) := by
      refine Integrable.of_bound hFst.aestronglyMeasurable (|F s' Z| + K * r)
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      have h1 := (empiricalStep_mvt hcap (hst w)).1
      have h2 : ‖empiricalStep_st v x Z w - Z‖ ≤ r := by
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.1 (hst w)
      have h3 := abs_sub_abs_le_abs_sub (F s' (empiricalStep_st v x Z w)) (F s' Z)
      nlinarith [mul_le_mul_of_nonneg_left h2 hK]
    have hlin : ∀ y, Integrable (fun w : Site l → ℝ => boxInd x w * w y) (stdGauss (Site l)) :=
      fun y => by
        refine Integrable.of_bound ((empiricalStep_boxInd_meas x).mul
          (measurable_pi_apply y)).aestronglyMeasurable x (ae_of_all _ fun w => ?_)
        rw [Real.norm_eq_abs]
        unfold boxInd
        split_ifs with h
        · rw [one_mul]
          exact h y
        · rw [zero_mul, abs_zero]
          exact hx0
    have e : (fun w => F s' (empiricalStep_st v x Z w) - F s' Z -
        boxInd x w * Real.sqrt v * ∑ y, w y * fderiv ℝ (F s) Z (Pi.single y 1)) =
        fun w => F s' (empiricalStep_st v x Z w) - F s' Z -
          ∑ y, (Real.sqrt v * fderiv ℝ (F s) Z (Pi.single y 1)) * (boxInd x w * w y) := by
      funext w
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ => by ring
    have hA : Integrable (fun w => F s' (empiricalStep_st v x Z w) - F s' Z)
        (stdGauss (Site l)) := hFint.sub (integrable_const _)
    have hS : Integrable (fun w : Site l → ℝ => ∑ y,
        (Real.sqrt v * fderiv ℝ (F s) Z (Pi.single y 1)) * (boxInd x w * w y))
        (stdGauss (Site l)) := integrable_finsetSum _ fun y _ => (hlin y).const_mul _
    rw [e, integral_sub hA hS, integral_sub hFint (integrable_const _), integral_const,
      probReal_univ, one_smul, integral_finsetSum _ fun y _ => (hlin y).const_mul _]
    simp only [integral_const_mul, empiricalStep_integral_boxInd, mul_zero,
      Finset.sum_const_zero, sub_zero]
  · -- the Gaussian step
    set U : Set (Site l → ℝ) := {z | ContDiffAt ℝ 3 (F s') z} with hU
    have hUo : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      exact (hz.eventually (by simp)).mono fun z' h => h
    have hFU : ContDiffOn ℝ 3 (F s') U := fun z hz => hz.contDiffWithinAt
    have hball : Metric.closedBall Z (Real.sqrt v * x) ⊆ U := fun z hz => (hcap z hz).1
    have h := gaussStep_taylor hUo hFU Z hv hx hball fun z hz i hi => (hcap z hz).2 i hi
    have e : (fun w => F s' (empiricalStep_st v x Z w)) =
        fun w => if w ∈ gaussFreezeSet x then F s' (Z + Real.sqrt v • w) else F s' Z := by
      funext w
      unfold empiricalStep_st
      split_ifs <;> rfl
    rw [e]
    exact h

end Step

/-! ### The step coefficients along the run -/

section Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
/-- The noise coefficients `B_y = ∂_{Z_y}𝓛(Z_j, s_{k₀+j})` of step `j` on the active event (lower
limits of the difference quotients), `0` off it. -/
def stoppedRunSteps_B (E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (j : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℝ :=
  of fun a b => if frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω then
    empiricalStep_pd (fun Z => (stateData' (H0 ω) E γ (Z, gridTime g (k₀ + j))).Lap a b)
      (famSt g γ G x k₀ z₀ H0 ω j).2 y else 0

open scoped Classical in
/-- The drift error `ℛ_j = ℛ(Z_j, s_{k₀+j})` of (5.22) of step `j` on the active event, `0`
off it. -/
def stoppedRunSteps_R (E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (j : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℝ :=
  of fun a b => if frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω then
    stateRes' (H0 ω) E γ ((famSt g γ G x k₀ z₀ H0 ω j).2, gridTime g (k₀ + j)) a b else 0

open scoped Classical in
/-- The `ℱ_{k₀+j}`-measurable input `((H₀, Z_j, B), 1_{active})` of the centred step `j`. -/
def stoppedRunSteps_Y (E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (hsym : ∀ ω, RealSym (H0 ω))
    (j : ℕ) (ω : GridSpace (Site l) n Ωs) :
    ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) ×
      (Site l → Matrix (Site l) (Site l) ℝ)) × ℝ :=
  ((⟨H0 ω, hsym ω⟩, (famSt g γ G x k₀ z₀ H0 ω j).2,
    fun y => stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω),
    if frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω then 1 else 0)

/-- The increment of `𝓛_ab` over the step from node `k` with draw `w`, minus its linear part
`1_box√v_k Σ_y w_y B_y`, times the active indicator. -/
def stoppedRunSteps_f (E γ : ℝ) (g : GridNodes n) (x : ℝ) (k : ℕ) (a b : Site l)
    (Y : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) ×
      (Site l → Matrix (Site l) (Site l) ℝ)) × ℝ) (w : Site l → ℝ) : ℝ :=
  Y.2 * ((stateData' Y.1.1.val E γ
      (empiricalStep_st (g.stepVarN γ k) x Y.1.2.1 w, gridTime g (k + 1))).Lap a b -
    (stateData' Y.1.1.val E γ (Y.1.2.1, gridTime g (k + 1))).Lap a b -
    boxInd x w * Real.sqrt (g.stepVarN γ k) * ∑ y, w y * Y.1.2.2 y a b)

/-- The second-order part `d_j` of step `j`: the centred increment of `𝓛` minus its linear part,
`0` after the last step. -/
def stoppedRunSteps_dd (E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (hsym : ∀ ω, RealSym (H0 ω))
    (j : ℕ) (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℝ :=
  of fun a b => if k₀ + j < n then
    stoppedRunSteps_f E γ g x (k₀ + j) a b (stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j ω)
        (drawAt ω (k₀ + j)) -
      ∫ w, stoppedRunSteps_f E γ g x (k₀ + j) a b
        (stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j ω) w ∂stdGauss (Site l)
  else 0

/-- The deterministic bound `2V²N_g^{A_F}(v_kx² + √v_k xΔ_k)`, `k = k₀ + j`, of
`Σ_ab |d_j(a, b)|`. -/
def stoppedRunSteps_ddc (g : GridNodes n) (γ x V Ng AF : ℝ) (k₀ j : ℕ) : ℝ :=
  2 * V ^ 2 * Ng ^ AF * (g.stepVarN γ (k₀ + j) * x ^ 2 +
    Real.sqrt (g.stepVarN γ (k₀ + j)) * x * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)))

/-- The measurability along the run: the base matrix, the run state and the active event at
step `j`, and the noise coefficients `B_y` and the drift error `ℛ` of step `j`, are
`ℱ_{k₀+j}`-measurable. -/
theorem stoppedRunSteps_BR_meas {E γ : ℝ} (hγ : 0 < γ) {g : GridNodes n}
    {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)} {x : ℝ} {k₀ : ℕ}
    {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ} (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ G p.1.val k})
    (hdom : ∀ ω k, ∀ Z ∈ G (H0 ω) k, (Z, gridTime g k) ∈ rootDomain' (H0 ω) E γ) (j : ℕ) :
    (∀ y a b, Measurable[gridPast (k₀ + j)]
      fun ω => stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω a b) ∧
    (∀ a b, Measurable[gridPast (k₀ + j)]
      fun ω => stoppedRunSteps_R E γ g G x k₀ z₀ H0 j ω a b) ∧
    Measurable[gridPast (k₀ + j)] (stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j) := by
  classical
  obtain ⟨hθ, hζ, -, hact⟩ := empiricalLineRun_state_meas (g := g) (γ := γ) (x := x)
    hsym hH0 hz₀ hGm j
  set θζ : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
    (Site l → ℝ) := fun ω => (⟨H0 ω, hsym ω⟩, (famSt g γ G x k₀ z₀ H0 ω j).2) with hθζ
  have hθζm : Measurable[gridPast (k₀ + j)] θζ := hθ.prodMk hζ
  have hB : ∀ y a b, Measurable[gridPast (k₀ + j)]
      fun ω => stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω a b := by
    intro y a b
    have h1 := empiricalStep_pd_meas
      (fun (θ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) Z =>
        (stateData' θ.val E γ (Z, gridTime g (k₀ + j))).Lap a b)
      (stoppedRunSteps_data_meas hγ (gridTime g (k₀ + j)) a b).2.1 y
    have h2 := h1.comp hθζm
    unfold stoppedRunSteps_B
    simp only [of_apply]
    exact Measurable.ite hact h2 measurable_const
  refine ⟨hB, fun a b => ?_, ?_⟩
  · obtain ⟨R, hRm, hR⟩ := stoppedRunSteps_res_meas (l := l) (E := E) hγ (gridTime g (k₀ + j)) a b
    have e : (fun ω => stoppedRunSteps_R E γ g G x k₀ z₀ H0 j ω a b) = fun ω =>
        if frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω then R (θζ ω) else 0 := by
      funext ω
      unfold stoppedRunSteps_R
      simp only [of_apply]
      split_ifs with h
      · exact hR (θζ ω) (hdom ω _ _ h.2)
      · rfl
    rw [e]
    exact Measurable.ite hact (hRm.comp hθζm) measurable_const
  · have hBm : Measurable[gridPast (k₀ + j)]
        fun ω => fun y => stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω :=
      @Measurable.of_eval _ _ _ (gridPast (k₀ + j)) _ _ fun y =>
        @Measurable.of_eval _ _ _ (gridPast (k₀ + j)) _ _ fun a =>
          @Measurable.of_eval _ _ _ (gridPast (k₀ + j)) _ _ fun b => hB y a b
    have hI : Measurable[gridPast (k₀ + j)]
        fun ω => if frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω then (1 : ℝ) else 0 :=
      Measurable.ite hact measurable_const measurable_const
    have h3 : Measurable[gridPast (k₀ + j)] fun ω =>
        ((⟨H0 ω, hsym ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
          (famSt g γ G x k₀ z₀ H0 ω j).2,
          fun y => stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω) :=
      hθ.prodMk (hζ.prodMk hBm)
    exact h3.prodMk hI

/-- The data `c`, `D` of step `j` of the frozen process are `ℱ_{k₀+j}`-measurable. -/
theorem stoppedRunSteps_dat_meas {E γ : ℝ} (hγ : 0 < γ) {g : GridNodes n}
    {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)} {x : ℝ} {k₀ : ℕ}
    {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ} (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ G p.1.val k}) (j : ℕ) (a b : Site l) :
    Measurable[gridPast (k₀ + j)] (fun ω => (famDat E γ g G x k₀ z₀ H0 ω j).mass a) ∧
      Measurable[gridPast (k₀ + j)] (fun ω => (famDat E γ g G x k₀ z₀ H0 ω j).D a b) := by
  obtain ⟨hθ, hζ, -, -⟩ := empiricalLineRun_state_meas (g := g) (γ := γ) (x := x)
    hsym hH0 hz₀ hGm j
  have hθζ : Measurable[gridPast (k₀ + j)] fun ω =>
      ((⟨H0 ω, hsym ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
        (famSt g γ G x k₀ z₀ H0 ω j).2) := hθ.prodMk hζ
  obtain ⟨hm, -, hD⟩ := stoppedRunSteps_data_meas (l := l) (E := E) hγ (gridTime g (k₀ + j)) a b
  have h1 := hm.comp hθζ
  have h2 := hD.comp hθζ
  exact ⟨h1, h2⟩

end Run

/-! ### The second-order parts of the steps -/

section RunDd

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The increment `f_ab` of one step is jointly Borel in its input and the draw. -/
theorem stoppedRunSteps_f_meas {E γ : ℝ} (hγ : 0 < γ) (g : GridNodes n) (x : ℝ) (k : ℕ)
    (a b : Site l) : Measurable (Function.uncurry (stoppedRunSteps_f E γ g x k a b)) := by
  have hst : Measurable fun q : (Site l → ℝ) × (Site l → ℝ) =>
      empiricalStep_st (g.stepVarN γ k) x q.1 q.2 := by
    classical
    unfold empiricalStep_st
    exact Measurable.ite ((empiricalStep_freeze_meas x).preimage measurable_snd) (by fun_prop)
      measurable_fst
  have hL := (stoppedRunSteps_data_meas (l := l) (E := E) hγ (gridTime g (k + 1)) a b).2.1
  have h1 : Measurable fun q : (({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) ×
      (Site l → Matrix (Site l) (Site l) ℝ)) × ℝ) × (Site l → ℝ) =>
      (stateData' q.1.1.1.val E γ
        (empiricalStep_st (g.stepVarN γ k) x q.1.1.2.1 q.2, gridTime g (k + 1))).Lap a b := by
    have hp : Measurable fun q : (({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) ×
      (Site l → Matrix (Site l) (Site l) ℝ)) × ℝ) × (Site l → ℝ) =>
        (q.1.1.1, empiricalStep_st (g.stepVarN γ k) x q.1.1.2.1 q.2) :=
      measurable_fst.fst.fst.prodMk (hst.comp (measurable_fst.fst.snd.fst.prodMk measurable_snd))
    have h := hL.comp hp
    exact h
  have h2 : Measurable fun q : (({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) ×
      (Site l → Matrix (Site l) (Site l) ℝ)) × ℝ) × (Site l → ℝ) =>
      (stateData' q.1.1.1.val E γ (q.1.1.2.1, gridTime g (k + 1))).Lap a b := by
    have hp : Measurable fun q : (({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) ×
      (Site l → Matrix (Site l) (Site l) ℝ)) × ℝ) × (Site l → ℝ) => (q.1.1.1, q.1.1.2.1) :=
      measurable_fst.fst.fst.prodMk measurable_fst.fst.snd.fst
    have h := hL.comp hp
    exact h
  have h3 : Measurable fun q : (({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) ×
      (Site l → Matrix (Site l) (Site l) ℝ)) × ℝ) × (Site l → ℝ) =>
      ∑ y, q.2 y * q.1.1.2.2 y a b :=
    Finset.measurable_sum _ fun y _ => ((measurable_pi_apply y).comp measurable_snd).mul
      ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
        ((measurable_pi_apply y).comp measurable_fst.fst.snd.snd)))
  have h4 := measurable_fst.snd.mul ((h1.sub h2).sub
    ((((empiricalStep_boxInd_meas (ι := Site l) x).comp measurable_snd).mul_const
      (Real.sqrt (g.stepVarN γ k))).mul h3))
  exact h4

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On the active event the noise coefficients are the partial derivatives of `𝓛` at
`(Z_j, s_{k₀+j})`. -/
theorem stoppedRunSteps_B_eq {E γ : ℝ} {g : GridNodes n}
    {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)} {x : ℝ} {k₀ : ℕ}
    {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ} {j : ℕ}
    {ω : GridSpace (Site l) n Ωs} (hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω) {a b : Site l}
    (hd : DifferentiableAt ℝ
      (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g (k₀ + j))).Lap a b)
      (famSt g γ G x k₀ z₀ H0 ω j).2) (y : Site l) :
    stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω a b =
      fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g (k₀ + j))).Lap a b)
        (famSt g γ G x k₀ z₀ H0 ω j).2 (Pi.single y 1) := by
  classical
  unfold stoppedRunSteps_B
  simp only [of_apply, hact, ↓reduceIte]
  exact empiricalStep_pd_eq hd y

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The noise coefficients are symmetric. -/
theorem stoppedRunSteps_B_symm {E γ : ℝ} {g : GridNodes n}
    {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)} {x : ℝ} {k₀ : ℕ}
    {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ} (hsym : ∀ ω, RealSym (H0 ω))
    (j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs) (a b : Site l) :
    stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω b a =
      stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω a b := by
  classical
  have e : (fun Z => (stateData' (H0 ω) E γ (Z, gridTime g (k₀ + j))).Lap b a) =
      fun Z => (stateData' (H0 ω) E γ (Z, gridTime g (k₀ + j))).Lap a b :=
    funext fun Z => stoppedRunSteps_lap_symm (H0 ω) (hsym ω) E γ _ a b
  unfold stoppedRunSteps_B
  simp only [of_apply]
  rw [e]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On the active event, with `𝓛_ab(·, s_{k₀+j})` differentiable at `Z_j` for every `b`, the
noise coefficients have zero row sums. -/
theorem stoppedRunSteps_B_rowsum {E γ : ℝ} (hγ : 0 < γ) {g : GridNodes n}
    {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)} {x : ℝ} {k₀ : ℕ}
    {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
    {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ} (hsym : ∀ ω, RealSym (H0 ω))
    {j : ℕ} {ω : GridSpace (Site l) n Ωs} (hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω)
    {a : Site l} (hd : ∀ b, DifferentiableAt ℝ
      (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g (k₀ + j))).Lap a b)
      (famSt g γ G x k₀ z₀ H0 ω j).2) (y : Site l) :
    ∑ b, stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω a b = 0 := by
  rw [Finset.sum_congr rfl fun b _ => stoppedRunSteps_B_eq hact (hd b) y,
    ← sum_apply, ← fderiv_fun_sum fun b _ => hd b]
  have e : (fun Z' => ∑ b, (stateData' (H0 ω) E γ (Z', gridTime g (k₀ + j))).Lap a b) =
      fun _ => 0 := funext fun Z' => stoppedRunSteps_lap_rowsum (hsym ω) hγ _ a
  rw [e]
  simp

variable {E γ Ng AF : ℝ} {g : GridNodes n}
  {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)} {x : ℝ} {k₀ : ℕ}
  {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
  {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The step-ball caps and the gradient increment bound the increment minus its linear part:
`|f_ab| ≤ N_g^{A_F}(v_kx² + √v_k xΔ_k)` at every draw, `k = k₀ + j`. -/
theorem stoppedRunSteps_f_bound (hγ : 0 < γ) (hN : 0 ≤ Ng) (hx : 1 ≤ x)
    (hsym : ∀ ω, RealSym (H0 ω))
    (hcap : ∀ a b, FamCap g γ x Ng AF G H0 fun H s Z => (stateData' H E γ (Z, s)).Lap a b)
    (hB1 : ∀ a b ω k, ∀ Z ∈ G (H0 ω) k,
      DifferentiableAt ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z ∧
      ‖fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g (k + 1))).Lap a b) Z -
          fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z‖ ≤
        Ng ^ AF * (gridTime g (k + 1) - gridTime g k))
    (j : ℕ) (a b : Site l) (ω : GridSpace (Site l) n Ωs) (w : Site l → ℝ) :
    |stoppedRunSteps_f E γ g x (k₀ + j) a b (stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j ω) w| ≤
      Ng ^ AF * (g.stepVarN γ (k₀ + j) * x ^ 2 + Real.sqrt (g.stepVarN γ (k₀ + j)) * x *
        (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))) := by
  classical
  have hv := (empiricalStep_stepVar_le g hγ.le (k₀ + j)).1
  have hΔ : 0 ≤ gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) :=
    sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ _))
  have hK : 0 ≤ Ng ^ AF := Real.rpow_nonneg hN AF
  have hx0 : 0 ≤ x := by linarith
  set Z := (famSt g γ G x k₀ z₀ H0 ω j).2 with hZdef
  set F : ℝ → (Site l → ℝ) → ℝ := fun s Z' => (stateData' (H0 ω) E γ (Z', s)).Lap a b with hF
  by_cases hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω
  · have hZ : Z ∈ G (H0 ω) (k₀ + j) := hact.2
    obtain ⟨hcapZ, -, -⟩ := hcap a b ω (k₀ + j) Z hZ
    obtain ⟨hd, hgrad⟩ := hB1 a b ω (k₀ + j) Z hZ
    have hpair : Measurable fun Z' : Site l → ℝ =>
        ((⟨H0 ω, hsym ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), Z') :=
      measurable_const.prodMk measurable_id
    have hFm : Measurable (F (gridTime g (k₀ + j + 1))) := by
      have h := (stoppedRunSteps_data_meas (l := l) (E := E) hγ (gridTime g (k₀ + j + 1))
        a b).2.1.comp hpair
      exact h
    have key := (stoppedRunSteps_step (F := F) (Z := Z) (s := gridTime g (k₀ + j))
      (s' := gridTime g (k₀ + j + 1)) hv hx hFm hcapZ hgrad).1 w
    have hY : stoppedRunSteps_f E γ g x (k₀ + j) a b
        (stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j ω) w =
        F (gridTime g (k₀ + j + 1)) (empiricalStep_st (g.stepVarN γ (k₀ + j)) x Z w) -
          F (gridTime g (k₀ + j + 1)) Z - boxInd x w * Real.sqrt (g.stepVarN γ (k₀ + j)) *
            ∑ y, w y * fderiv ℝ (F (gridTime g (k₀ + j))) Z (Pi.single y 1) := by
      have hB : ∀ y, stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω a b =
          fderiv ℝ (F (gridTime g (k₀ + j))) Z (Pi.single y 1) := fun y =>
        stoppedRunSteps_B_eq hact hd y
      unfold stoppedRunSteps_f stoppedRunSteps_Y
      simp only [hact, ↓reduceIte, one_mul, hB]
      rfl
    rw [hY]
    exact key
  · have hY : stoppedRunSteps_f E γ g x (k₀ + j) a b
        (stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j ω) w = 0 := by
      unfold stoppedRunSteps_f stoppedRunSteps_Y
      simp only [hact, ↓reduceIte, zero_mul]
    rw [hY, abs_zero]
    positivity

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The increment of one step is symmetric in `(a, b)` and has zero row sums at every draw. -/
theorem stoppedRunSteps_f_symm (hγ : 0 < γ) (hsym : ∀ ω, RealSym (H0 ω))
    (hB1 : ∀ a b ω k, ∀ Z ∈ G (H0 ω) k,
      DifferentiableAt ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z ∧
      ‖fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g (k + 1))).Lap a b) Z -
          fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z‖ ≤
        Ng ^ AF * (gridTime g (k + 1) - gridTime g k))
    (j : ℕ) (ω : GridSpace (Site l) n Ωs) (w : Site l → ℝ) :
    (∀ a b, stoppedRunSteps_f E γ g x (k₀ + j) b a
        (stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j ω) w =
      stoppedRunSteps_f E γ g x (k₀ + j) a b
        (stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j ω) w) ∧
    ∀ a, ∑ b, stoppedRunSteps_f E γ g x (k₀ + j) a b
      (stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j ω) w = 0 := by
  constructor
  · intro a b
    unfold stoppedRunSteps_f stoppedRunSteps_Y
    dsimp only
    rw [stoppedRunSteps_lap_symm (H0 ω) (hsym ω) E γ _ a b,
      stoppedRunSteps_lap_symm (H0 ω) (hsym ω) E γ _ a b]
    simp only [stoppedRunSteps_B_symm hsym j _ ω a b]
  · intro a
    by_cases hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω
    · have hZ : (famSt g γ G x k₀ z₀ H0 ω j).2 ∈ G (H0 ω) (k₀ + j) := hact.2
      have hB : ∀ y, ∑ b, stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω a b = 0 := fun y =>
        stoppedRunSteps_B_rowsum hγ hsym hact (fun b => (hB1 a b ω (k₀ + j) _ hZ).1) y
      unfold stoppedRunSteps_f stoppedRunSteps_Y
      simp only [hact, ↓reduceIte, one_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, stoppedRunSteps_lap_rowsum (hsym ω) hγ,
        stoppedRunSteps_lap_rowsum (hsym ω) hγ, ← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.mul_sum, hB, mul_zero, Finset.sum_const_zero, sub_zero]
    · unfold stoppedRunSteps_f stoppedRunSteps_Y
      simp only [hact, ↓reduceIte, zero_mul, Finset.sum_const_zero]

/-- The second-order parts `d_j`: symmetric with zero row sums, `ℱ_{k₀+j+1}`-measurable, with
conditional mean `0` given `ℱ_{k₀+j}`, and `Σ_ab |d_j(a, b)|` at most
`2V²N_g^{A_F}(v_kx² + √v_k xΔ_k)`, `V = L²`. -/
theorem stoppedRunSteps_dd_props (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (hγ : 0 < γ) (hN : 0 ≤ Ng) (hx : 1 ≤ x) (hsym : ∀ ω, RealSym (H0 ω))
    (hH0 : Measurable[gridPast k₀] H0) (hz₀ : Measurable[gridPast k₀] z₀)
    (hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ G p.1.val k})
    (hdom : ∀ ω k, ∀ Z ∈ G (H0 ω) k, (Z, gridTime g k) ∈ rootDomain' (H0 ω) E γ)
    (hcap : ∀ a b, FamCap g γ x Ng AF G H0 fun H s Z => (stateData' H E γ (Z, s)).Lap a b)
    (hB1 : ∀ a b ω k, ∀ Z ∈ G (H0 ω) k,
      DifferentiableAt ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z ∧
      ‖fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g (k + 1))).Lap a b) Z -
          fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z‖ ≤
        Ng ^ AF * (gridTime g (k + 1) - gridTime g k))
    (j : ℕ) :
    (∀ ω, (stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω)ᵀ =
        stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω ∧
      ∀ a, ∑ b, stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b = 0) ∧
    (∀ a b, Measurable[gridPast (k₀ + j + 1)]
      fun ω => stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b) ∧
    (∀ a b, (gridMeasure P)[fun ω => stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b |
      gridPast (k₀ + j)] =ᵐ[gridMeasure P] 0) ∧
    ∀ ω, ∑ a, ∑ b, |stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b| ≤
      stoppedRunSteps_ddc g γ x ((l : ℝ) ^ 2) Ng AF k₀ j := by
  classical
  have hprob : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  set Y := stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j with hYdef
  set bd := Ng ^ AF * (g.stepVarN γ (k₀ + j) * x ^ 2 + Real.sqrt (g.stepVarN γ (k₀ + j)) * x *
    (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))) with hbd
  have hb : ∀ a b ω w, |stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω) w| ≤ bd :=
    fun a b ω w => stoppedRunSteps_f_bound hγ hN hx hsym hcap hB1 j a b ω w
  have hYm := (stoppedRunSteps_BR_meas (x := x) hγ hsym hH0 hz₀ hGm hdom j).2.2
  have hfm := fun a b => stoppedRunSteps_f_meas (l := l) (E := E) hγ g x (k₀ + j) a b
  have hint : ∀ a b ω, Integrable (stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω))
      (stdGauss (Site l)) := fun a b ω => by
    have hpair : Measurable fun w : Site l → ℝ => (Y ω, w) := measurable_const.prodMk measurable_id
    have hm : Measurable (stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω)) := by
      have h := (hfm a b).comp hpair
      exact h
    exact Integrable.of_bound hm.aestronglyMeasurable bd
      (ae_of_all _ fun w => (Real.norm_eq_abs _).le.trans (hb a b ω w))
  have hbd0 : 0 ≤ bd := by
    have hv := (empiricalStep_stepVar_le g hγ.le (k₀ + j)).1
    have hΔ : 0 ≤ gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) :=
      sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ _))
    have hK : 0 ≤ Ng ^ AF := Real.rpow_nonneg hN AF
    have hx0 : 0 ≤ x := by linarith
    rw [hbd]
    positivity
  have hs : ∀ ω w, (∀ a b, stoppedRunSteps_f E γ g x (k₀ + j) b a (Y ω) w =
        stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω) w) ∧
      ∀ a, ∑ b, stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω) w = 0 := fun ω w =>
    stoppedRunSteps_f_symm (x := x) (k₀ := k₀) (z₀ := z₀) (G := G) hγ hsym hB1 j ω w
  refine ⟨fun ω => ⟨?_, fun a => ?_⟩, fun a b => ?_, fun a b => ?_, fun ω => ?_⟩
  · ext a b
    rw [transpose_apply]
    unfold stoppedRunSteps_dd
    simp only [of_apply]
    have e : stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω) =
        stoppedRunSteps_f E γ g x (k₀ + j) b a (Y ω) :=
      funext fun w => (hs ω w).1 b a
    rw [e]
  · unfold stoppedRunSteps_dd
    simp only [of_apply]
    split_ifs
    · rw [Finset.sum_sub_distrib, (hs ω _).2 a,
        ← integral_finsetSum _ fun b _ => hint a b ω]
      have e : (fun w => ∑ b, stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω) w) = fun _ => 0 :=
        funext fun w => (hs ω w).2 a
      rw [e, integral_zero, sub_zero]
    · exact Finset.sum_const_zero
  · by_cases hk : k₀ + j < n
    · obtain ⟨-, -, h3, -⟩ := empiricalStep_center P hk Y hYm _ (hfm a b) (hb a b)
      have e : (fun ω => stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b) = fun ω =>
          stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω) (drawAt ω (k₀ + j)) -
            ∫ w, stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω) w ∂stdGauss (Site l) := by
        funext ω
        unfold stoppedRunSteps_dd
        simp only [of_apply, hk, ↓reduceIte]
        rfl
      rw [e]
      exact h3
    · have e : (fun ω => stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b) = fun _ => 0 := by
        funext ω
        unfold stoppedRunSteps_dd
        simp only [of_apply, hk, ↓reduceIte]
      rw [e]
      exact measurable_const
  · by_cases hk : k₀ + j < n
    · obtain ⟨-, -, -, h4⟩ := empiricalStep_center P hk Y hYm _ (hfm a b) (hb a b)
      have e : (fun ω => stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b) = fun ω =>
          stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω) (drawAt ω (k₀ + j)) -
            ∫ w, stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω) w ∂stdGauss (Site l) := by
        funext ω
        unfold stoppedRunSteps_dd
        simp only [of_apply, hk, ↓reduceIte]
        rfl
      rw [e]
      exact h4
    · have e : (fun ω => stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b) =
          (0 : GridSpace (Site l) n Ωs → ℝ) := by
        funext ω
        unfold stoppedRunSteps_dd
        simp only [of_apply, hk, ↓reduceIte, Pi.zero_apply]
      rw [e, condExp_zero]
  · have hent : ∀ a b, |stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b| ≤ 2 * bd := by
      intro a b
      unfold stoppedRunSteps_dd
      simp only [of_apply]
      split_ifs
      · have h1 := hb a b ω (drawAt ω (k₀ + j))
        have h2 : |∫ w, stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω) w ∂stdGauss (Site l)| ≤
            bd := by
          have h := norm_integral_le_of_norm_le_const (μ := stdGauss (Site l))
            (f := stoppedRunSteps_f E γ g x (k₀ + j) a b (Y ω)) (C := bd)
            (ae_of_all _ fun w => (Real.norm_eq_abs _).le.trans (hb a b ω w))
          rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
        exact (abs_sub _ _).trans (by linarith)
      · rw [abs_zero]
        linarith
    calc ∑ a, ∑ b, |stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b| ≤
          ∑ _a : Site l, ∑ _b : Site l, 2 * bd :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b
      _ = ((Fintype.card (Site l) : ℕ) : ℝ) * ((Fintype.card (Site l) : ℕ) : ℝ) * (2 * bd) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = stoppedRunSteps_ddc g γ x ((l : ℝ) ^ 2) Ng AF k₀ j := by
          rw [empiricalLineRun_card, hbd]
          unfold stoppedRunSteps_ddc
          ring

end RunDd

/-! ### The remainders of the steps -/

section RunEe

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The remainder `e_j` of the step decomposition of step `j` of the frozen process: the
increment of `𝓛` plus `Δ_j𝓛Γ⁻¹𝓛`, minus `Δ_jℛ_j`, the linear part `1_box√v Σ_y ξ_y B_y` and
the second-order part `d_j`. -/
def stoppedRunSteps_ee (E γ : ℝ) (g : GridNodes n)
    (G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace (Site l) n Ωs → Site l → ℝ)
    (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (hsym : ∀ ω, RealSym (H0 ω))
    (j : ℕ) (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℝ :=
  (SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω (j + 1))).Lap -
      (SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω j)).Lap +
      (gridTime g (k₀ + (j + 1)) - gridTime g (k₀ + j)) •
        ((SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω j)).Lap *
          (SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω j)).Ginv *
          (SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω j)).Lap) -
    (gridTime g (k₀ + (j + 1)) - gridTime g (k₀ + j)) • stoppedRunSteps_R E γ g G x k₀ z₀ H0 j ω -
    (boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j))) •
      (∑ y, drawAt ω (k₀ + j) y • stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω) -
    stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω

variable {E γ Ng AF : ℝ} {g : GridNodes n}
  {G : Matrix (Site l) (Site l) ℂ → ℕ → Set (Site l → ℝ)} {x : ℝ} {k₀ : ℕ}
  {z₀ : GridSpace (Site l) n Ωs → Site l → ℝ}
  {H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The frozen process after an active step `j` is the step `st(v_k, x, Z_j, ξ_k)`. -/
theorem stoppedRunSteps_next {j : ℕ} {ω : GridSpace (Site l) n Ωs}
    (hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω) :
    (famSt g γ G x k₀ z₀ H0 ω (j + 1)).2 = empiricalStep_st (g.stepVarN γ (k₀ + j)) x
      (famSt g γ G x k₀ z₀ H0 ω j).2 (drawAt ω (k₀ + j)) := by
  classical
  unfold famSt empiricalStep_st
  by_cases hbox : ∀ y, |drawAt ω (k₀ + j) y| ≤ x
  · have hb' : drawAt ω (k₀ + j) ∈ gaussFreezeSet x := hbox
    rw [empiricalStep_move g γ (G (H0 ω)) x k₀ z₀ ω j hact hbox]
    simp only [hb', ↓reduceIte]
  · have hb' : drawAt ω (k₀ + j) ∉ gaussFreezeSet x := hbox
    rw [empiricalStep_stay g γ (G (H0 ω)) x k₀ z₀ ω j fun h => hbox h.2]
    simp only [hb', ↓reduceIte]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On an active step `j < n − k₀` with `Δ_k ≤ 1`, `k = k₀ + j`, every entry of the remainder is
at most `N_g^{A_F} taylorErr(|Λ|, v_k, x) + (|Λ| + 2)N_g^{A_F}Δ_k²`. -/
theorem stoppedRunSteps_ee_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hN : 0 ≤ Ng) (hx : 1 ≤ x)
    (hsym : ∀ ω, RealSym (H0 ω))
    (hdom : ∀ ω k, ∀ Z ∈ G (H0 ω) k, (Z, gridTime g k) ∈ rootDomain' (H0 ω) E γ)
    (hcap : ∀ a b, FamCap g γ x Ng AF G H0 fun H s Z => (stateData' H E γ (Z, s)).Lap a b)
    (hB1 : ∀ a b ω k, ∀ Z ∈ G (H0 ω) k,
      DifferentiableAt ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z ∧
      ‖fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g (k + 1))).Lap a b) Z -
          fderiv ℝ (fun Z' => (stateData' (H0 ω) E γ (Z', gridTime g k)).Lap a b) Z‖ ≤
        Ng ^ AF * (gridTime g (k + 1) - gridTime g k))
    {j : ℕ} {ω : GridSpace (Site l) n Ωs} (hact : frozenActive g γ (G (H0 ω)) x k₀ z₀ j ω)
    (hk : k₀ + j < n) (hΔ1 : gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) ≤ 1) (a b : Site l) :
    |stoppedRunSteps_ee E γ g G x k₀ z₀ H0 hsym j ω a b| ≤
      Ng ^ AF * taylorErr (Fintype.card (Site l)) (g.stepVarN γ (k₀ + j)) x +
        ((Fintype.card (Site l) : ℝ) + 2) * Ng ^ AF *
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) ^ 2 := by
  classical
  have hprob : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  set Z := (famSt g γ G x k₀ z₀ H0 ω j).2 with hZdef
  set s := gridTime g (k₀ + j) with hs
  set s' := gridTime g (k₀ + j + 1) with hs'
  set v := g.stepVarN γ (k₀ + j) with hvdef
  set w := drawAt ω (k₀ + j) with hw
  set K := Ng ^ AF with hKdef
  set F : ℝ → (Site l → ℝ) → ℝ := fun t Z' => (stateData' (H0 ω) E γ (Z', t)).Lap a b with hF
  have hZ : Z ∈ G (H0 ω) (k₀ + j) := hact.2
  obtain ⟨hcapZ, hT, hL⟩ := hcap a b ω (k₀ + j) Z hZ
  obtain ⟨hd, hgrad⟩ := hB1 a b ω (k₀ + j) Z hZ
  have hdomZ : (Z, s) ∈ rootDomain' (H0 ω) E γ := hdom ω _ Z hZ
  have hv0 := (empiricalStep_stepVar_le g hγ.le (k₀ + j)).1
  have hvγ := (empiricalStep_stepVar_le g hγ.le (k₀ + j)).2
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ _))
  have hK : 0 ≤ K := Real.rpow_nonneg hN AF
  have hx0 : 0 ≤ x := by linarith
  have hpair : Measurable fun Z' : Site l → ℝ =>
      ((⟨H0 ω, hsym ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), Z') :=
    measurable_const.prodMk measurable_id
  have hFm : Measurable (F s') := by
    have h := (stoppedRunSteps_data_meas (l := l) (E := E) hγ s' a b).2.1.comp hpair
    exact h
  obtain ⟨-, hmean, hstep⟩ := stoppedRunSteps_step (F := F) (Z := Z) (s := s) (s' := s')
    hv0 hx hFm hcapZ hgrad
  -- the entries of the pieces
  have hpre : (SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω (j + 1))).Lap a b =
      F s' (empiricalStep_st v x Z w) := by
    unfold famDat
    rw [stoppedRunSteps_ofResp_lap _ _ hγ, stoppedRunSteps_next hact]
    rfl
  have hdat : (SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω j)).Lap =
      (stateData' (H0 ω) E γ (Z, s)).Lap := by
    unfold famDat
    rw [stoppedRunSteps_ofResp_lap _ _ hγ]
  have hGinv : (SpatialData.ofResp (famDat E γ g G x k₀ z₀ H0 ω j)).Ginv =
      diagonal fun y => 1 / (stateData' (H0 ω) E γ (Z, s)).mass y := rfl
  have hR : stoppedRunSteps_R E γ g G x k₀ z₀ H0 j ω a b =
      deriv (fun t => F t Z) s + remVar γ s / 2 * laplacianAt (F s) Z +
        ((stateData' (H0 ω) E γ (Z, s)).Lap *
          diagonal (fun y => 1 / (stateData' (H0 ω) E γ (Z, s)).mass y) *
          (stateData' (H0 ω) E γ (Z, s)).Lap) a b := by
    unfold stoppedRunSteps_R
    simp only [of_apply, hact, ↓reduceIte]
    exact stoppedRunSteps_res_eq (hsym ω) hγ hdomZ a b
  have hB : ∀ y, stoppedRunSteps_B E γ g G x k₀ z₀ H0 j y ω a b =
      fderiv ℝ (F s) Z (Pi.single y 1) := fun y => stoppedRunSteps_B_eq hact hd y
  have hf : ∀ w', stoppedRunSteps_f E γ g x (k₀ + j) a b
      (stoppedRunSteps_Y E γ g G x k₀ z₀ H0 hsym j ω) w' =
      F s' (empiricalStep_st v x Z w') - F s' Z -
        boxInd x w' * Real.sqrt v * ∑ y, w' y * fderiv ℝ (F s) Z (Pi.single y 1) := by
    intro w'
    unfold stoppedRunSteps_f stoppedRunSteps_Y
    simp only [hact, ↓reduceIte, one_mul, hB]
    rfl
  have hdd : stoppedRunSteps_dd E γ g G x k₀ z₀ H0 hsym j ω a b =
      (F s' (empiricalStep_st v x Z w) - F s' Z -
        boxInd x w * Real.sqrt v * ∑ y, w y * fderiv ℝ (F s) Z (Pi.single y 1)) -
      ((∫ w', F s' (empiricalStep_st v x Z w') ∂stdGauss (Site l)) - F s' Z) := by
    unfold stoppedRunSteps_dd
    simp only [of_apply, hk, ↓reduceIte]
    rw [hf, funext hf, hmean]
  have hee : stoppedRunSteps_ee E γ g G x k₀ z₀ H0 hsym j ω a b =
      (F s' Z - F s Z) + ((∫ w', F s' (empiricalStep_st v x Z w') ∂stdGauss (Site l)) - F s' Z) -
        (s' - s) * (deriv (fun t => F t Z) s + remVar γ s / 2 * laplacianAt (F s) Z) := by
    unfold stoppedRunSteps_ee
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply]
    rw [hpre, hdat, hGinv, hR, hdd]
    simp only [hB]
    have e1 : (stateData' (H0 ω) E γ (Z, s)).Lap a b = F s Z := rfl
    rw [e1]
    have e2 : gridTime g (k₀ + (j + 1)) = s' := rfl
    rw [e2]
    ring
  rw [hee]
  -- the drift of one entry
  have hL1 : |laplacianAt (F s') Z| ≤ (Fintype.card (Site l) : ℝ) * K := by
    refine (empiricalStep_lap_le (F s') Z).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact ((hcapZ Z (Metric.mem_closedBall_self (by positivity))).2 2 (by simp))
  have hvβ := empiricalStep_vβ g hγ hγ1 (k₀ + j) hΔ1
  have hβ0 : 0 ≤ remVar γ s := mul_nonneg hγ.le (Real.exp_pos _).le
  have hβ1 : remVar γ s ≤ 1 := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (empiricalStep_time_nonneg g (k₀ + j)))
    unfold remVar
    nlinarith [Real.exp_pos (-s)]
  have hvΔ : v ≤ s' - s := hvγ.trans (by nlinarith)
  have hdrift := (empiricalStep_drift (T := F s' Z - F s Z) (Ds := deriv (fun t => F t Z) s)
    (L0 := laplacianAt (F s) Z) (L1 := laplacianAt (F s') Z)
    (I := (∫ w', F s' (empiricalStep_st v x Z w') ∂stdGauss (Site l)) - F s' Z)
    (by simpa only [sub_sub] using hT) hL hL1 (by simpa only [sub_sub] using hstep) hvβ hv0 hvΔ
    hΔ1 hβ0 hβ1 hK (Nat.cast_nonneg _)).1
  exact hdrift

end RunEe

/-! ### The budgets of the second-order parts and of the remainders -/

section Budget

/-- `t^{3/2} = t√t` for `t ≥ 0`. -/
theorem stoppedRunSteps_rpow32 {t : ℝ} (ht : 0 ≤ t) : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' ht (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- `N^b = N^a N^{b−a}` for `a ≤ b`. -/
theorem stoppedRunSteps_pow_split {N : ℝ} (a b : ℕ) (hab : a ≤ b) :
    N ^ b = N ^ a * N ^ (b - a) := by
  rw [← pow_add, Nat.add_sub_cancel' hab]

/-- The squared bounds of the second-order parts: for `0 ≤ v_j ≤ Δ_j ≤ μ`, `K²μ = N^{−36}`,
`ΣΔ_j ≤ N`, `1 ≤ d ≤ N`, `1 ≤ x`, `x² ≤ N` and `N ≥ 16`,
`Σ_j (2d²K(v_jx² + √v_j xΔ_j))² ≤ N^{−24}`. -/
theorem stoppedRunSteps_budget_dd {N d x K μ : ℝ} (hN : 16 ≤ N) (hd : 1 ≤ d) (hdN : d ≤ N)
    (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N) (hK : 1 ≤ K) (hμ : K * K * μ = 1 / N ^ 36) (t : ℕ)
    (v Δ : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) (hvΔ : ∀ j, v j ≤ Δ j) (hΔμ : ∀ j, Δ j ≤ μ)
    (hsΔ : ∑ j ∈ Finset.range t, Δ j ≤ N) :
    ∑ j ∈ Finset.range t, (2 * d ^ 2 * K * (v j * x ^ 2 + Real.sqrt (v j) * x * Δ j)) ^ 2 ≤
      1 / N ^ 24 := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hxN' : x ≤ N := by nlinarith
  have hμ0 : 0 ≤ μ := by
    have h1 : 0 < K * K := by positivity
    have h2 : 0 < 1 / N ^ 36 := by positivity
    rw [← hμ] at h2
    exact (pos_of_mul_pos_right h2 h1.le).le
  have hμ1 : μ ≤ 1 := by
    have h1 : 1 / N ^ 36 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hN1
    nlinarith [mul_le_mul hK hK zero_le_one (by linarith : (0 : ℝ) ≤ K)]
  have hstep : ∀ j, (2 * d ^ 2 * K * (v j * x ^ 2 + Real.sqrt (v j) * x * Δ j)) ^ 2 ≤
      64 * Δ j / N ^ 30 := by
    intro j
    have hΔ0 : 0 ≤ Δ j := (hv j).trans (hvΔ j)
    have hΔ1 : Δ j ≤ 1 := (hΔμ j).trans hμ1
    have hs1 : Real.sqrt (v j) ≤ 1 := Real.sqrt_le_one.mpr ((hvΔ j).trans hΔ1)
    have hin : v j * x ^ 2 + Real.sqrt (v j) * x * Δ j ≤ 2 * N * Δ j := by
      have h1 : v j * x ^ 2 ≤ Δ j * N := mul_le_mul (hvΔ j) hxN (sq_nonneg _) hΔ0
      have h2 : Real.sqrt (v j) * x * Δ j ≤ 1 * N * Δ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul hs1 hxN' hx0 zero_le_one) hΔ0
      linarith
    have hin0 : 0 ≤ v j * x ^ 2 + Real.sqrt (v j) * x * Δ j := by
      have := Real.sqrt_nonneg (v j); have := hv j; positivity
    have hd2 : d ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by linarith) hdN 2
    have h1 : 2 * d ^ 2 * K * (v j * x ^ 2 + Real.sqrt (v j) * x * Δ j) ≤
        2 * N ^ 2 * K * (2 * N * Δ j) := by gcongr
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    refine h2.trans ?_
    have e : (2 * N ^ 2 * K * (2 * N * Δ j)) ^ 2 = 16 * N ^ 6 * Δ j * (K * K * Δ j) := by ring
    rw [e]
    have h3 : K * K * Δ j ≤ 1 / N ^ 36 := by
      rw [← hμ]; exact mul_le_mul_of_nonneg_left (hΔμ j) (by positivity)
    calc 16 * N ^ 6 * Δ j * (K * K * Δ j) ≤ 16 * N ^ 6 * Δ j * (1 / N ^ 36) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16 * Δ j / N ^ 30 := by
          rw [stoppedRunSteps_pow_split 6 36 (by norm_num)]
          field_simp
          norm_num
          ring
      _ ≤ 64 * Δ j / N ^ 30 := by gcongr; norm_num
  calc _ ≤ ∑ j ∈ Finset.range t, 64 * Δ j / N ^ 30 := Finset.sum_le_sum fun j _ => hstep j
    _ = 64 / N ^ 30 * ∑ j ∈ Finset.range t, Δ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 64 / N ^ 30 * N := mul_le_mul_of_nonneg_left hsΔ (by positivity)
    _ ≤ 1 / N ^ 24 := by
        rw [stoppedRunSteps_pow_split 24 30 (by norm_num), div_mul_eq_mul_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : (64 : ℝ) ≤ N ^ 5 := by
          calc (64 : ℝ) ≤ 16 ^ 5 := by norm_num
            _ ≤ N ^ 5 := pow_le_pow_left₀ (by norm_num) hN 5
        have : N ^ (30 - 24) = N ^ 5 * N := by norm_num; ring
        rw [this]
        have hp : 0 < N ^ 24 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h5 (mul_nonneg hp.le hN0.le)]

/-- The total of the remainders: for `0 ≤ v_j ≤ Δ_j ≤ μ`, `K²μ = N^{−36}`, `Σv_j ≤ 1`,
`ΣΔ_j ≤ N`, `1 ≤ d ≤ N`, `1 ≤ x`, `x² ≤ N`, `N ≥ 16`, `t ≤ n` and the tail
`e^{−x²/2} · 2ndN^{19}K ≤ 1`,
`Σ_{j<t} d²(K taylorErr(d, v_j, x) + (d + 2)KΔ_j²) ≤ N^{−14}`. -/
theorem stoppedRunSteps_budget_ee {N d x K μ : ℝ} {n t : ℕ} (hN : 16 ≤ N) (hd : 1 ≤ d)
    (hdN : d ≤ N) (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N) (hK : 1 ≤ K) (hμ : K * K * μ = 1 / N ^ 36)
    (ht : t ≤ n) (he : Real.exp (-x ^ 2 / 2) * (2 * n * d * N ^ 19 * K) ≤ 1)
    (v Δ : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) (hvΔ : ∀ j, v j ≤ Δ j) (hΔμ : ∀ j, Δ j ≤ μ)
    (hsv : ∑ j ∈ Finset.range t, v j ≤ 1) (hsΔ : ∑ j ∈ Finset.range t, Δ j ≤ N) :
    ∑ j ∈ Finset.range t, d ^ 2 * (K * taylorErr d (v j) x + (d + 2) * K * Δ j ^ 2) ≤
      1 / N ^ 14 := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hxN' : x ≤ N := by nlinarith
  have hμ0 : 0 ≤ μ := by
    have h1 : 0 < K * K := by positivity
    have h2 : 0 < 1 / N ^ 36 := by positivity
    rw [← hμ] at h2
    exact (pos_of_mul_pos_right h2 h1.le).le
  have hμ1 : μ ≤ 1 := by
    have h1 : 1 / N ^ 36 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hN1
    nlinarith [mul_le_mul hK hK zero_le_one (by linarith : (0 : ℝ) ≤ K)]
  set e := Real.exp (-x ^ 2 / 2) with he_def
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  -- the three parts of one step
  have hA : ∀ j, d ^ 2 * (K * (d ^ (3 / 2 : ℝ) * v j ^ (3 / 2 : ℝ) / 2)) ≤
      v j / (8 * N ^ 14) := by
    intro j
    have hv0 := hv j
    have hΔ1 : Δ j ≤ 1 := (hΔμ j).trans hμ1
    rw [stoppedRunSteps_rpow32 hd0, stoppedRunSteps_rpow32 hv0]
    have hsq : (d ^ 3 * K * Real.sqrt (d * v j)) ^ 2 ≤ (1 / (4 * N ^ 14)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hd0 hv0)]
      have h1 : d ^ 7 ≤ N ^ 7 := pow_le_pow_left₀ hd0 hdN 7
      have h2 : K * K * v j ≤ 1 / N ^ 36 := by
        rw [← hμ]; exact mul_le_mul_of_nonneg_left ((hvΔ j).trans (hΔμ j)) (by positivity)
      calc (d ^ 3 * K) ^ 2 * (d * v j) = d ^ 7 * (K * K * v j) := by ring
        _ ≤ N ^ 7 * (1 / N ^ 36) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ ≤ (1 / (4 * N ^ 14)) ^ 2 := by
            rw [div_pow, one_pow, mul_pow, stoppedRunSteps_pow_split 7 36 (by norm_num),
              mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have e1 : N ^ (36 - 7) = N ^ 28 * N := by norm_num; ring
            have e2 : (N ^ 14) ^ 2 = N ^ 28 := by ring
            rw [e1, e2]
            have hp : 0 < N ^ 7 * N ^ 28 := by positivity
            nlinarith
    have hle := empiricalStep_le_of_sq (by positivity) (by positivity) hsq
    have e : d ^ 2 * (K * (d * Real.sqrt d * (v j * Real.sqrt (v j)) / 2)) =
        d ^ 3 * K * Real.sqrt (d * v j) * v j / 2 := by
      rw [Real.sqrt_mul hd0]; ring
    rw [e]
    calc d ^ 3 * K * Real.sqrt (d * v j) * v j / 2 ≤ 1 / (4 * N ^ 14) * v j / 2 := by gcongr
      _ = v j / (8 * N ^ 14) := by field_simp; ring
  have hB : 0 < n → ∀ j, d ^ 2 * (K * ((Real.sqrt (v j) / x + v j / 2) * gaussTail d x)) ≤
      9 / 4 / (n * N ^ 16) := by
    intro hn j
    have hv0 := hv j
    have hΔ1 : Δ j ≤ 1 := (hΔμ j).trans hμ1
    have hv1 : v j ≤ 1 := (hvΔ j).trans hΔ1
    have hs1 : Real.sqrt (v j) / x ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact (Real.sqrt_le_one.mpr hv1).trans hx
    have hfac : Real.sqrt (v j) / x + v j / 2 ≤ 3 / 2 := by linarith
    have hfac0 : 0 ≤ Real.sqrt (v j) / x + v j / 2 := by positivity
    have hxd : x + 1 + d ≤ 3 * N := by linarith
    unfold gaussTail
    have hdKe : d * K * e ≤ 1 / (2 * n * N ^ 19) := by
      rw [le_div_iff₀ (by positivity)]
      calc d * K * e * (2 * n * N ^ 19) = e * (2 * n * d * N ^ 19 * K) := by ring
        _ ≤ 1 := he
    have hd2 : d ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hd0 hdN 2
    calc d ^ 2 * (K * ((Real.sqrt (v j) / x + v j / 2) * (d * (x + 1 + d) * e))) =
          d ^ 2 * (Real.sqrt (v j) / x + v j / 2) * (x + 1 + d) * (d * K * e) := by ring
      _ ≤ N ^ 2 * (3 / 2) * (3 * N) * (1 / (2 * n * N ^ 19)) := by
          have : 0 ≤ x + 1 + d := by linarith
          gcongr
      _ = 9 / 4 / (n * N ^ 16) := by
          rw [stoppedRunSteps_pow_split 16 19 (by norm_num)]
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          field_simp
          ring
  have hC : ∀ j, d ^ 2 * ((d + 2) * K * Δ j ^ 2) ≤ 3 * Δ j / N ^ 33 := by
    intro j
    have hΔ0 : 0 ≤ Δ j := (hv j).trans (hvΔ j)
    have hd3 : d ^ 2 * (d + 2) ≤ 3 * N ^ 3 := by
      have : d ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hd0 hdN 3
      nlinarith [sq_nonneg d]
    have hKΔ : K * Δ j ≤ 1 / N ^ 36 := by
      rw [← hμ]
      calc K * Δ j ≤ K * μ := mul_le_mul_of_nonneg_left (hΔμ j) hK0
        _ ≤ K * K * μ := by nlinarith [mul_nonneg hK0 hμ0]
    calc d ^ 2 * ((d + 2) * K * Δ j ^ 2) = (d ^ 2 * (d + 2)) * (K * Δ j) * Δ j := by ring
      _ ≤ (3 * N ^ 3) * (1 / N ^ 36) * Δ j := by gcongr
      _ = 3 * Δ j / N ^ 33 := by
          rw [stoppedRunSteps_pow_split 3 36 (by norm_num)]
          field_simp
  rcases Nat.eq_zero_or_pos t with ht0 | htp
  · subst ht0
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  have hn : 0 < n := lt_of_lt_of_le htp ht
  have hstep : ∀ j, d ^ 2 * (K * taylorErr d (v j) x + (d + 2) * K * Δ j ^ 2) ≤
      v j / (8 * N ^ 14) + 9 / 4 / (n * N ^ 16) + 3 * Δ j / N ^ 33 := by
    intro j
    have e : d ^ 2 * (K * taylorErr d (v j) x + (d + 2) * K * Δ j ^ 2) =
        d ^ 2 * (K * (d ^ (3 / 2 : ℝ) * v j ^ (3 / 2 : ℝ) / 2)) +
        d ^ 2 * (K * ((Real.sqrt (v j) / x + v j / 2) * gaussTail d x)) +
        d ^ 2 * ((d + 2) * K * Δ j ^ 2) := by
      unfold taylorErr; ring
    rw [e]
    exact add_le_add (add_le_add (hA j) (hB hn j)) (hC j)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range t) => hstep j
  have eA : ∑ j ∈ Finset.range t, v j / (8 * N ^ 14) =
      (∑ j ∈ Finset.range t, v j) / (8 * N ^ 14) := (Finset.sum_div _ _ _).symm
  have eB : ∑ _j ∈ Finset.range t, 9 / 4 / ((n : ℝ) * N ^ 16) =
      (t : ℝ) * (9 / 4 / (n * N ^ 16)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have eC : ∑ j ∈ Finset.range t, 3 * Δ j / N ^ 33 =
      3 * (∑ j ∈ Finset.range t, Δ j) / N ^ 33 := by
    rw [← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, eA, eB, eC] at hsum
  refine hsum.trans ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htn : (t : ℝ) ≤ n := by exact_mod_cast ht
  have h1 : (∑ j ∈ Finset.range t, v j) / (8 * N ^ 14) ≤ 1 / (8 * N ^ 14) := by gcongr
  have h2 : (t : ℝ) * (9 / 4 / (n * N ^ 16)) ≤ 9 / 4 / N ^ 16 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < N ^ 16 := by positivity
    nlinarith
  have h3 : 3 * (∑ j ∈ Finset.range t, Δ j) / N ^ 33 ≤ 3 * N / N ^ 33 := by gcongr
  have h4 : 9 / 4 / N ^ 16 + 3 * N / N ^ 33 ≤ 1 / (2 * N ^ 14) := by
    rw [stoppedRunSteps_pow_split 14 16 (by norm_num),
      stoppedRunSteps_pow_split 14 33 (by norm_num)]
    have e1 : N ^ (16 - 14) = N ^ 2 := rfl
    have e2 : N ^ (33 - 14) = N ^ 19 := rfl
    rw [e1, e2]
    have hN2 : (256 : ℝ) ≤ N ^ 2 := by nlinarith
    have hN19 : N ^ 2 * N ≤ N ^ 19 := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hN1 (by norm_num)
    have hp : 0 < N ^ 14 := by positivity
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have hp2 : 0 < N ^ 2 := by positivity
    have hp19 : 0 < N ^ 19 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hN19 (by positivity : (0 : ℝ) ≤ 3 * N ^ 14 * 2 * N ^ 14),
      mul_le_mul_of_nonneg_left hN2 (by positivity : (0 : ℝ) ≤ N ^ 14 * N ^ 19 * N ^ 14)]
  have h5 : 1 / (8 * N ^ 14) + 1 / (2 * N ^ 14) ≤ 1 / N ^ 14 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have hp : 0 < N ^ 14 := by positivity
    nlinarith [mul_pos hp hp]
  linarith

/-- The truncation level `x ≥ truncCap(d, n, N, A_F + 17)` gives
`e^{−x²/2} · 2ndN^{19}N^{A_F} ≤ 1`. -/
theorem stoppedRunSteps_tail {d n : ℕ} {Ng AF x : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hN : 1 ≤ Ng)
    (hAF : 0 ≤ AF) (hx : truncCap d n Ng (AF + 17) ≤ x) :
    Real.exp (-x ^ 2 / 2) * (2 * n * d * Ng ^ 19 * Ng ^ AF) ≤ 1 := by
  have hN0 : 0 < Ng := by linarith
  have h2nd : (1 : ℝ) ≤ 2 * n * d := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hl1 := Real.log_nonneg h2nd
  have hl2 := Real.log_nonneg hN
  set T := 2 * Real.log (2 * n * d) + 2 * (AF + 17 + 2) * Real.log Ng with hT
  have hT0 : 0 ≤ T := by positivity
  have hx2 : T ≤ x ^ 2 := by
    have h0 : 0 ≤ truncCap d n Ng (AF + 17) := Real.sqrt_nonneg _
    have h1 := pow_le_pow_left₀ h0 hx 2
    unfold truncCap at h1
    rwa [Real.sq_sqrt hT0] at h1
  have e2 : (Ng : ℝ) ^ (19 : ℕ) = Ng ^ (19 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_num
  have e3 : Real.exp ((AF + 19) * Real.log Ng) = Ng ^ (19 : ℝ) * Ng ^ AF := by
    rw [← Real.rpow_add hN0, Real.rpow_def_of_pos hN0]; ring_nf
  have e : 2 * n * d * Ng ^ 19 * Ng ^ AF =
      Real.exp (Real.log (2 * n * d) + (AF + 19) * Real.log Ng) := by
    rw [Real.exp_add, Real.exp_log (by linarith), e3, e2]
    ring
  rw [e, ← Real.exp_add]
  refine Real.exp_le_one_iff.2 ?_
  rw [hT] at hx2
  linarith

/-- `N^{A_F} · N^{A_F} · N^{−(2A_F+36)} = N^{−36}`. -/
theorem stoppedRunSteps_mesh {Ng AF : ℝ} (hN : 0 < Ng) :
    Ng ^ AF * Ng ^ AF * Ng ^ (-(2 * AF + 36)) = 1 / Ng ^ 36 := by
  rw [← Real.rpow_add hN, ← Real.rpow_add hN, one_div, ← Real.rpow_natCast, ← Real.rpow_neg hN.le]
  congr 1
  push_cast
  ring

variable {n : ℕ}

/-- The node times are at most the last one. -/
theorem stoppedRunSteps_time_le (g : GridNodes n) (m : ℕ) : gridTime g m ≤ gridTime g n := by
  unfold gridTime
  refine g.strictMono.monotone ?_
  rw [Fin.mk_le_mk]
  omega

/-- The step lengths `Δ_{k₀+j}`, `j < t`, add up to at most `s_n − s_{k₀}`. -/
theorem stoppedRunSteps_sumΔ (g : GridNodes n) (k₀ t : ℕ) :
    ∑ j ∈ Finset.range t, (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) ≤
      gridTime g n - gridTime g k₀ := by
  have h : ∑ j ∈ Finset.range t, (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) =
      gridTime g (k₀ + t) - gridTime g (k₀ + 0) :=
    Finset.sum_range_sub (fun j => gridTime g (k₀ + j)) t
  rw [h, add_zero]
  have := stoppedRunSteps_time_le g (k₀ + t)
  linarith

/-- The step variances `v_{k₀+j}`, `j < t`, add up to at most `γ`. -/
theorem stoppedRunSteps_sumv (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k₀ t : ℕ) :
    ∑ j ∈ Finset.range t, g.stepVarN γ (k₀ + j) ≤ γ := by
  have h := empiricalStep_sum_stepVar g hγ (Nat.le_add_right k₀ t)
  rwa [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h

/-- The step variance is at most `β_kΔ_k`, `β_k = γe^{−s_k}`. -/
theorem stoppedRunSteps_v_le (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    g.stepVarN γ k ≤ remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) := by
  rw [empiricalStep_stepVar_eq]
  unfold remVar
  have hmono := empiricalStep_time_mono g (Nat.le_succ k)
  have h1 : Real.exp (-gridTime g (k + 1)) =
      Real.exp (-gridTime g k) * Real.exp (-(gridTime g (k + 1) - gridTime g k)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 := Real.add_one_le_exp (-(gridTime g (k + 1) - gridTime g k))
  rw [h1]
  have h3 : 0 ≤ γ * Real.exp (-gridTime g k) := by positivity
  nlinarith

end Budget

/-! ### The step bounds at a guarded state -/

section Bounds

/-- The step bounds of §6.2.4 at a guarded state `(Z, s_{k₀+j})` (from (5.22), (5.23) and (5.26)):
with `ℛ` the drift error of (5.22) and `B_y = ∂_{Z_y}𝓛`, step `j` of a track with the data of
the state satisfies the drift bounds with `r_row = C√(Jγ)`, `r_sm = Cγ`, `C_disp = K_I`, and the
bracket rates with `v = (C_q(√J𝒜² + J) + 1)γ`. -/
theorem stoppedRunSteps_bounds (q J Ac KV KI κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1) (hJ : 1 ≤ J)
    (hA : 1 ≤ Ac) (hκp : 0 ≤ κp) :
    ∃ Cs Cr Cq m₀ : ℝ, 0 < Cs ∧ 0 ≤ Cr ∧ 0 < Cq ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ) (g : GridNodes n)
      (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (T : Track l) (k₀ j : ℕ) (Z : Site l → ℝ)
      (Rm : Matrix (Site l) (Site l) ℝ) (B : Site l → Matrix (Site l) (Site l) ℝ),
      RealSym H0 → 0 < γ → m₀ ≤ 1 / γ →
      (Z, gridTime g (k₀ + j)) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, gridTime g (k₀ + j))) q J Ac KV KI 40 →
      T.dat j = SpatialData.ofResp (stateData' H0 E γ (Z, gridTime g (k₀ + j))) →
      T.s j = gridTime g (k₀ + j) → T.s (j + 1) = gridTime g (k₀ + j + 1) →
      (∀ a b, Rm a b = stateRes' H0 E γ (Z, gridTime g (k₀ + j)) a b) →
      (∀ a b, DifferentiableAt ℝ
        (fun Z' => (stateData' H0 E γ (Z', gridTime g (k₀ + j))).Lap a b) Z) →
      (∀ y a b, B y a b = fderiv ℝ
        (fun Z' => (stateData' H0 E γ (Z', gridTime g (k₀ + j))).Lap a b) Z (Pi.single y 1)) →
      StepBounds g γ k₀ T (1 / γ) κm κp ((Cq * (Real.sqrt J * Ac ^ 2 + J) + 1) * γ)
        (Cs * Real.sqrt (J * γ)) (Cr * γ) KI Rm B j := by
  obtain ⟨Cs, hCs, m1, hEq⟩ := resp_spatialEq' q J Ac KV KI hq hJ hA
  obtain ⟨Cs', hCs', m2, hSm⟩ := resp_smoothTests' q J Ac KV KI hq hJ hA
  obtain ⟨Cq, hCq, hBr⟩ := resp_bracketRates' q hq
  refine ⟨Cs, Cs' * J ^ 2 * Ac ^ 2 * (2 * κp + 4) ^ 2, Cq, max m1 m2, hCs, by positivity, hCq, ?_⟩
  intro l _ n g H0 E γ T k₀ j Z Rm B hH hγ hm hp hguard hdat hs hs' hR hd hB
  set s := gridTime g (k₀ + j) with hsdef
  set d := stateData' H0 E γ (Z, s) with hddef
  obtain ⟨hRs, hRr, -, -, hrow⟩ :=
    hEq l H0 E γ (Z, s) hH hγ hp ((le_max_left _ _).trans hm) hguard
  have hsqh : Real.sqrt d.h = 1 / ellAt (1 / γ) s := empiricalStep_sqrt_h H0 E hγ (Z, s)
  have hρ : ∀ a b, SpatialData.rho (ellAt (1 / γ) (T.s j)) a b = d.rho a b := by
    intro a b
    rw [hs]
    unfold SpatialData.rho RespData.rho
    rw [hsqh]
    ring
  have hc : (T.dat j).c = d.mass := by rw [hdat]; rfl
  have hD : ∀ a b, (T.dat j).D a b = d.D a b := by intro a b; rw [hdat]; rfl
  have hP : ∀ a b, (T.dat j).P a b = d.P a b := by
    intro a b
    unfold SpatialData.P RespData.P
    rw [hD, hc]
    ring
  have hvar : ∀ (f : Site l → ℝ) a, (T.dat j).varAt f a = d.varAt (fun b => (f b : ℂ)) a := by
    intro f a
    unfold SpatialData.varAt RespData.varAt
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hP, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hβ0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have hDN : ∀ y a b, stateDN' H0 E γ (Z, s) y a b = Real.sqrt (remVar γ s) * B y a b := by
    intro y a b
    rw [stoppedRunSteps_dn_eq (hd a b), hB]
  have hΔ0 : 0 ≤ gridTime g (k₀ + j + 1) - s :=
    sub_nonneg.2 (empiricalStep_time_mono g (Nat.le_succ _))
  have hvβ := stoppedRunSteps_v_le g hγ.le (k₀ + j)
  have hv0 := (empiricalStep_stepVar_le g hγ.le (k₀ + j)).1
  have hrate : Cq * γ * (Real.sqrt J * Ac ^ 2 + J) ≤ (Cq * (Real.sqrt J * Ac ^ 2 + J) + 1) * γ := by
    nlinarith
  have hrate0 : 0 ≤ Cq * γ * (Real.sqrt J * Ac ^ 2 + J) := by
    have : 0 ≤ Real.sqrt J * Ac ^ 2 + J := by positivity
    positivity
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun y => ⟨?_, ?_⟩, ?_, ?_⟩
  · ext a b
    rw [transpose_apply, hR, hR]
    exact hRs b a
  · intro a
    simp only [hR]
    exact hRr a
  · intro a
    simp only [hρ, hR, hc]
    exact hrow a
  · intro G hG f h α β hα hβ hf hh
    rw [hs] at hG
    set k' := ⌊(l : ℝ) * Real.sqrt d.h⌋₊ with hk'def
    have hell : 0 < ellAt (1 / γ) s := by unfold ellAt; positivity
    have hk' : (k' : ℝ) * ellAt (1 / γ) s ≤ l := by
      have h1 : (k' : ℝ) ≤ l * Real.sqrt d.h := Nat.floor_le (by positivity)
      rw [hsqh] at h1
      calc (k' : ℝ) * ellAt (1 / γ) s ≤ l * (1 / ellAt (1 / γ) s) * ellAt (1 / γ) s :=
            mul_le_mul_of_nonneg_right h1 hell.le
        _ = l := by field_simp
    have hM := fun I => stoppedRunSteps_cell_card G hG hκp k' hk' I
    obtain ⟨α', hα'0, hα'le, hα'sum⟩ := stoppedRunSteps_cells G (respCell k') hM α
    obtain ⟨β', hβ'0, hβ'le, hβ'sum⟩ := stoppedRunSteps_cells G (respCell k') hM β
    have hfa : ∀ a x, |f a - f x| ≤ α' (respCell k' x) * (1 + d.rho a x) ^ 3 := by
      intro a x
      have h1 := hf a x
      rw [hρ] at h1
      have h2 : 0 ≤ (1 + d.rho a x) ^ 3 := by
        have : 0 ≤ d.rho a x := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        positivity
      exact h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hα'le x)) h2)
    have hhb : ∀ a x, |h a - h x| ≤ β' (respCell k' x) * (1 + d.rho a x) ^ 3 := by
      intro a x
      have h1 := hh a x
      rw [hρ] at h1
      have h2 : 0 ≤ (1 + d.rho a x) ^ 3 := by
        have : 0 ≤ d.rho a x := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        positivity
      exact h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hβ'le x)) h2)
    have hsm := hSm l H0 E γ (Z, s) hH hγ hp ((le_max_right _ _).trans hm) hguard f h α' β'
      hα'0 hβ'0 hfa hhb
    have e : f ⬝ᵥ (Rm *ᵥ h) = ∑ a, ∑ b, f a * stateRes' H0 E γ (Z, s) a b * h b := by
      simp only [dotProduct, mulVec, hR, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    refine hsm.trans ?_
    have hκ4 : 0 ≤ 2 * κp + 4 := by linarith
    have hS1 : Real.sqrt (∑ i ∈ Finset.univ.image (respCell (l := l) k'), α' i ^ 2) ≤
        (2 * κp + 4) * Real.sqrt (∑ I, α I ^ 2) := by
      calc _ ≤ Real.sqrt ((2 * κp + 4) ^ 2 * ∑ I, α I ^ 2) := Real.sqrt_le_sqrt hα'sum
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ4]
    have hS2 : Real.sqrt (∑ i ∈ Finset.univ.image (respCell (l := l) k'), β' i ^ 2) ≤
        (2 * κp + 4) * Real.sqrt (∑ I, β I ^ 2) := by
      calc _ ≤ Real.sqrt ((2 * κp + 4) ^ 2 * ∑ I, β I ^ 2) := Real.sqrt_le_sqrt hβ'sum
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ4]
    have hC0 : 0 ≤ Cs' * J ^ 2 * Ac ^ 2 * γ := by positivity
    calc Cs' * J ^ 2 * Ac ^ 2 * γ *
          Real.sqrt (∑ i ∈ Finset.univ.image (respCell (l := l) k'), α' i ^ 2) *
          Real.sqrt (∑ i ∈ Finset.univ.image (respCell (l := l) k'), β' i ^ 2) ≤
          Cs' * J ^ 2 * Ac ^ 2 * γ * ((2 * κp + 4) * Real.sqrt (∑ I, α I ^ 2)) *
            ((2 * κp + 4) * Real.sqrt (∑ I, β I ^ 2)) := by
          gcongr
      _ = Cs' * J ^ 2 * Ac ^ 2 * (2 * κp + 4) ^ 2 * γ * Real.sqrt (∑ I, α I ^ 2) *
            Real.sqrt (∑ I, β I ^ 2) := by ring
  · intro a
    have hle : ∑ b, d.mass b * (1 + d.rho a b) ^ 40 * d.D a b ≤ d.I 40 :=
      le_ciSup (f := fun a => ∑ b, d.mass b * (1 + d.rho a b) ^ 40 * d.D a b)
        (Set.finite_range _).bddAbove a
    have hI : d.I 40 ≤ KI := hguard.2.2.2.1
    calc ∑ b, (T.dat j).P a b * (1 + SpatialData.rho (ellAt (1 / γ) (T.s j)) a b) ^ 40 =
          ∑ b, d.mass b * (1 + d.rho a b) ^ 40 * d.D a b :=
          Finset.sum_congr rfl fun b _ => by rw [hP, hρ]; unfold RespData.P; ring
      _ ≤ KI := hle.trans hI
  · ext a b
    rw [transpose_apply, hB, hB]
    have e : (fun Z' => (stateData' H0 E γ (Z', s)).Lap b a) =
        fun Z' => (stateData' H0 E γ (Z', s)).Lap a b :=
      funext fun Z' => stoppedRunSteps_lap_symm H0 hH E γ _ a b
    rw [e]
  · intro a
    simp only [hB]
    rw [← sum_apply, ← fderiv_fun_sum fun b _ => hd a b]
    have e : (fun Z' => ∑ b, (stateData' H0 E γ (Z', s)).Lap a b) = fun _ => 0 :=
      funext fun Z' => stoppedRunSteps_lap_rowsum hH hγ _ a
    rw [e]
    simp
  · intro f a
    have hbr := (hBr l H0 E γ J Ac (Z, s) hH hγ hp hguard.1 hguard.2.1 hguard.2.2.1
      (fun b => (f b : ℂ)) (fun b => (f b : ℂ))).1 a
    have e : ∀ y, ‖∑ b, ((stateDN' H0 E γ (Z, s) y a b / d.mass a : ℝ) : ℂ) * (f b : ℂ)‖ ^ 2 =
        remVar γ s * ((B y *ᵥ f) a / (T.dat j).c a) ^ 2 := by
      intro y
      have e2 : ∑ b, stateDN' H0 E γ (Z, s) y a b / d.mass a * f b =
          Real.sqrt (remVar γ s) * ((B y *ᵥ f) a / (T.dat j).c a) := by
        simp only [hDN, hc, mulVec, dotProduct]
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      have e1 : ∑ b, ((stateDN' H0 E γ (Z, s) y a b / d.mass a : ℝ) : ℂ) * (f b : ℂ) =
          ((∑ b, stateDN' H0 E γ (Z, s) y a b / d.mass a * f b : ℝ) : ℂ) := by
        push_cast; rfl
      rw [e1, e2, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hβ0.le]
    rw [← hddef] at hbr
    simp only [e] at hbr
    rw [← Finset.mul_sum] at hbr
    rw [hs, hs', hvar]
    have hS0 : 0 ≤ ∑ y, ((B y *ᵥ f) a / (T.dat j).c a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpos : 0 < Cq * γ * (Real.sqrt J * Ac ^ 2 + J) := by
      have : 0 < Real.sqrt J * Ac ^ 2 + J := by positivity
      positivity
    have hV0 : 0 ≤ d.varAt (fun b => (f b : ℂ)) a := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg hpos hneg
      nlinarith [mul_nonneg hβ0.le hS0]
    calc g.stepVarN γ (k₀ + j) * ∑ y, ((B y *ᵥ f) a / (T.dat j).c a) ^ 2 ≤
          (remVar γ s * (gridTime g (k₀ + j + 1) - s)) *
            ∑ y, ((B y *ᵥ f) a / (T.dat j).c a) ^ 2 := mul_le_mul_of_nonneg_right hvβ hS0
      _ = (gridTime g (k₀ + j + 1) - s) *
            (remVar γ s * ∑ y, ((B y *ᵥ f) a / (T.dat j).c a) ^ 2) := by ring
      _ ≤ (gridTime g (k₀ + j + 1) - s) *
            (Cq * γ * (Real.sqrt J * Ac ^ 2 + J) * d.varAt (fun b => (f b : ℂ)) a) :=
          mul_le_mul_of_nonneg_left hbr hΔ0
      _ = Cq * γ * (Real.sqrt J * Ac ^ 2 + J) * d.varAt (fun b => (f b : ℂ)) a *
            (gridTime g (k₀ + j + 1) - s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hV0) hΔ0
  · intro f h
    have hbr := (hBr l H0 E γ J Ac (Z, s) hH hγ hp hguard.1 hguard.2.1 hguard.2.2.1
      (fun b => (f b : ℂ)) (fun b => (h b : ℂ))).2
    have e : ∀ y, ‖∑ a, ∑ b, (f a : ℂ) * (stateDN' H0 E γ (Z, s) y a b : ℂ) * (h b : ℂ)‖ ^ 2 =
        remVar γ s * (f ⬝ᵥ (B y *ᵥ h)) ^ 2 := by
      intro y
      have e2 : ∑ a, ∑ b, f a * stateDN' H0 E γ (Z, s) y a b * h b =
          Real.sqrt (remVar γ s) * (f ⬝ᵥ (B y *ᵥ h)) := by
        simp only [hDN, mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have e1 : ∑ a, ∑ b, (f a : ℂ) * (stateDN' H0 E γ (Z, s) y a b : ℂ) * (h b : ℂ) =
          ((∑ a, ∑ b, f a * stateDN' H0 E γ (Z, s) y a b * h b : ℝ) : ℂ) := by
        push_cast; rfl
      rw [e1, e2, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hβ0.le]
    rw [← hddef] at hbr
    simp only [e] at hbr
    rw [← Finset.mul_sum] at hbr
    have eW : ∑ a, (T.dat j).c a * (T.dat j).varAt f a * (T.dat j).varAt h a =
        ∑ x, d.mass x * d.varAt (fun b => (f b : ℂ)) x * d.varAt (fun b => (h b : ℂ)) x := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hvar, hvar, hc]
    rw [hs, hs', eW]
    have hS0 : 0 ≤ ∑ y, (f ⬝ᵥ (B y *ᵥ h)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpos : 0 < Cq * γ := by positivity
    set W := ∑ x, d.mass x * d.varAt (fun b => (f b : ℂ)) x * d.varAt (fun b => (h b : ℂ)) x
    have hW0 : 0 ≤ W := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg hpos hneg
      nlinarith [mul_nonneg hβ0.le hS0]
    have hrate2 : Cq * γ ≤ (Cq * (Real.sqrt J * Ac ^ 2 + J) + 1) * γ := by
      have : 1 ≤ Real.sqrt J * Ac ^ 2 + J := by
        have := Real.sqrt_nonneg J
        nlinarith [sq_nonneg Ac]
      nlinarith
    calc g.stepVarN γ (k₀ + j) * ∑ y, (f ⬝ᵥ (B y *ᵥ h)) ^ 2 ≤
          (remVar γ s * (gridTime g (k₀ + j + 1) - s)) * ∑ y, (f ⬝ᵥ (B y *ᵥ h)) ^ 2 :=
          mul_le_mul_of_nonneg_right hvβ hS0
      _ = (gridTime g (k₀ + j + 1) - s) * (remVar γ s * ∑ y, (f ⬝ᵥ (B y *ᵥ h)) ^ 2) := by ring
      _ ≤ (gridTime g (k₀ + j + 1) - s) * (Cq * γ * W) := mul_le_mul_of_nonneg_left hbr hΔ0
      _ = Cq * γ * W * (gridTime g (k₀ + j + 1) - s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate2 hW0) hΔ0

/-- The masses at a guarded state with field cap `L²` are at least `L^{−6} ≥ N_g^{−8}`. -/
theorem stoppedRunSteps_mass_ge {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    {E γ q J Ac KV KI Ng : ℝ} {kI : ℕ} {p : (Site l → ℝ) × ℝ} (hγ : 0 < γ)
    (hp : p ∈ rootDomain' H0 E γ) (hguard : RespGuard (stateData' H0 E γ p) q J Ac KV KI kI)
    (hcap : FieldCap (stateData' H0 E γ p) ((l : ℝ) ^ 2)) (hN : (l : ℝ) ^ 2 ≤ Ng)
    (a : Site l) : Ng ^ (-8 : ℝ) ≤ (stateData' H0 E γ p).mass a := by
  set d := stateData' H0 E γ p with hd
  have hl : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    nlinarith
  have hN1 : 1 ≤ Ng := hl.trans hN
  have hy : 0 < d.y a := stoppedRunSteps_y_pos hp a
  have hh : 0 < d.h := by
    change 0 < remVar γ p.2 / (1 / γ)
    exact div_pos (mul_pos hγ (Real.exp_pos _)) (one_div_pos.mpr hγ)
  have h1 : 1 / d.h ≤ (l : ℝ) ^ 2 := hguard.2.2.2.2.2
  have h2 : 1 / d.y a ≤ (l : ℝ) ^ 2 := le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hcap a)
  have hh' : 1 / (l : ℝ) ^ 2 ≤ d.h := by
    rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hh] at h1; linarith
  have hy' : 1 / (l : ℝ) ^ 2 ≤ d.y a := by
    rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hy] at h2; linarith
  have hm : 1 / ((l : ℝ) ^ 2) ^ 3 ≤ d.mass a := by
    unfold RespData.mass
    calc 1 / ((l : ℝ) ^ 2) ^ 3 = 1 / (l : ℝ) ^ 2 * (1 / (l : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ d.h * d.y a ^ 2 := by
          have : (0 : ℝ) ≤ 1 / (l : ℝ) ^ 2 := by positivity
          gcongr
  refine le_trans ?_ hm
  have e : (Ng : ℝ) ^ (8 : ℝ) = Ng ^ (8 : ℕ) := by norm_cast
  rw [Real.rpow_neg (by linarith), e]
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  have h3 : ((l : ℝ) ^ 2) ^ 3 ≤ Ng ^ 3 := pow_le_pow_left₀ (by linarith) hN 3
  have h4 : Ng ^ 3 ≤ Ng ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
  linarith

end Bounds

end Anderson2D.Spatial
