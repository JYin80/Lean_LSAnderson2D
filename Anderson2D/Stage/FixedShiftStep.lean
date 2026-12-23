module

public import Anderson2D.Stage.FixedShiftState

/-!
# One step of the shifted resolvents

The equation of the shifted resolvents along the flow, §14.3 of Proposition 8 [wa:prop]: noise and
generator, derivative bounds, and the second-order expansion of one grid step.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

section Inverse

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [HasSummableGeomSeries 𝔸]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The first derivative of an inverse. -/
theorem fixed_inv_fderiv {M : E' → 𝔸} {q : E'} (hM : DifferentiableAt ℝ M q)
    (hu : IsUnit (M q)) (e : E') :
    fderiv ℝ (fun q => Ring.inverse (M q)) q e =
      -(Ring.inverse (M q) * fderiv ℝ M q e * Ring.inverse (M q)) := by
  obtain ⟨u, hu'⟩ := hu
  have h1 : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ 𝔸 ↑u⁻¹ ↑u⁻¹) (M q) := by
    rw [← hu']; exact hasFDerivAt_ringInverse u
  have h2 := (h1.comp q hM.hasFDerivAt).fderiv
  have h3 : (Ring.inverse ∘ M) = fun q => Ring.inverse (M q) := rfl
  rw [h3] at h2
  rw [h2, ← hu', Ring.inverse_unit]
  simp

/-- An inverse is as smooth as its argument. -/
theorem fixed_inv_smooth {M : E' → 𝔸} {q : E'} {k : ℕ∞} (hM : ContDiffAt ℝ k M q)
    (hu : IsUnit (M q)) : ContDiffAt ℝ k (fun q => Ring.inverse (M q)) q := by
  obtain ⟨u, hu'⟩ := hu
  have h1 : ContDiffAt ℝ k Ring.inverse (M q) := by
    rw [← hu']; exact contDiffAt_ringInverse ℝ u
  exact h1.comp q hM

/-- The second derivative of an inverse in one direction. -/
theorem fixed_inv_second {M : E' → 𝔸} {q : E'} (hM : ContDiffAt ℝ 2 M q)
    (hu : IsUnit (M q)) (e : E') :
    iteratedFDeriv ℝ 2 (fun q => Ring.inverse (M q)) q (fun _ => e) =
      (2 : ℝ) • (Ring.inverse (M q) * fderiv ℝ M q e * Ring.inverse (M q) * fderiv ℝ M q e *
        Ring.inverse (M q)) -
      Ring.inverse (M q) * iteratedFDeriv ℝ 2 M q (fun _ => e) * Ring.inverse (M q) := by
  have hN2 : ContDiffAt ℝ 2 (fun q => Ring.inverse (M q)) q :=
    fixed_inv_smooth (k := 2) hM hu
  have hdd : ∀ {f : E' → 𝔸}, ContDiffAt ℝ 2 f q → iteratedFDeriv ℝ 2 f q (fun _ => e) =
      fderiv ℝ (fun q => fderiv ℝ f q e) q e := fun {f} hf => by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) q :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply h1 (differentiableAt_const e)]
    simp
  have hMd : DifferentiableAt ℝ M q := hM.differentiableAt (by norm_num)
  have hdM : DifferentiableAt ℝ (fun q => fderiv ℝ M q e) q :=
    ((hM.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const e)
  have hNd : DifferentiableAt ℝ (fun q => Ring.inverse (M q)) q :=
    hN2.differentiableAt (by norm_num)
  have hev : (fun q => fderiv ℝ (fun q => Ring.inverse (M q)) q e) =ᶠ[nhds q]
      fun q => -(Ring.inverse (M q) * fderiv ℝ M q e * Ring.inverse (M q)) := by
    have h1 : ∀ᶠ q' in nhds q, IsUnit (M q') :=
      hMd.continuousAt.eventually (Units.isOpen.mem_nhds hu)
    have h2 : ∀ᶠ q' in nhds q, ContDiffAt ℝ 2 M q' := hM.eventually (by simp)
    filter_upwards [h1, h2] with q' h1 h2
    exact fixed_inv_fderiv (h2.differentiableAt (by norm_num)) h1 e
  rw [hdd hN2, hev.fderiv_eq, hdd hM]
  have h1 := (((hNd.hasFDerivAt.mul' hdM.hasFDerivAt).mul' hNd.hasFDerivAt).neg).fderiv
  have h2 : (-((fun q => Ring.inverse (M q)) * (fun q => fderiv ℝ M q e) *
      fun q => Ring.inverse (M q))) =
      fun q => -(Ring.inverse (M q) * fderiv ℝ M q e * Ring.inverse (M q)) := rfl
  rw [h2] at h1
  rw [h1]
  have h3 := fixed_inv_fderiv hMd hu e
  simp only [neg_apply, add_apply,
    smul_apply, Pi.mul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, h3]
  rw [two_smul]
  noncomm_ring

/-- The derivatives of order at most `3` of an inverse of norm at most `n`. -/
theorem fixed_inv_cap {U : Set E'} (hU : IsOpen U) {M : E' → 𝔸} {T n : ℝ} (hT : 1 ≤ T)
    (hn : 1 ≤ n) (hM : ContDiffOn ℝ 3 M U)
    (hMb : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j M q‖ ≤ T)
    (hu : ∀ q ∈ U, IsUnit (M q)) (hN : ∀ q ∈ U, ‖Ring.inverse (M q)‖ ≤ n) :
    branchStep_cap U (fun q => Ring.inverse (M q)) (13 * n ^ 4 * T ^ 3) := by
  set N : E' → 𝔸 := fun q => Ring.inverse (M q) with hNdef
  have hNc : ContDiffOn ℝ 3 N U := fun q hq =>
    (fixed_inv_smooth (k := 3) (hM.contDiffAt (hU.mem_nhds hq)) (hu q hq)).contDiffWithinAt
  have hn0 : 0 ≤ n := by linarith
  have hT0 : 0 ≤ T := by linarith
  have key : ∀ q₀ ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j N q₀‖ ≤
      n * ∑ i ∈ Finset.Icc 1 j, (j.choose i : ℝ) * T * ‖iteratedFDeriv ℝ (j - i) N q₀‖ := by
    intro q₀ hq j hj
    obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.1 hj
    set D : E' → 𝔸 := fun q => M q - M q₀ with hD
    have hDc : ContDiffOn ℝ 3 D U := hM.sub contDiffOn_const
    have hDN : ContDiffOn ℝ 3 (fun q => D q * N q) U := hDc.mul hNc
    have hrep : ∀ q ∈ U, N q = N q₀ - ContinuousLinearMap.mul ℝ 𝔸 (N q₀) (D q * N q) :=
      fun q hqU => by
        have h1 : N q₀ * M q₀ = 1 := Ring.inverse_mul_cancel _ (hu q₀ hq)
        have h2 : M q * N q = 1 := Ring.mul_inverse_cancel _ (hu q hqU)
        simp only [ContinuousLinearMap.mul_apply', hD, sub_mul, h2, mul_sub, mul_one]
        rw [← mul_assoc, h1, one_mul]; abel
    have heq : N =ᶠ[nhds q₀] fun q => N q₀ - ContinuousLinearMap.mul ℝ 𝔸 (N q₀) (D q * N q) :=
      Filter.eventually_of_mem (hU.mem_nhds hq) hrep
    have hc3 : ContDiffAt ℝ 3 (fun q => D q * N q) q₀ := hDN.contDiffAt (hU.mem_nhds hq)
    have hcL : ContDiffAt ℝ j (fun q => ContinuousLinearMap.mul ℝ 𝔸 (N q₀) (D q * N q)) q₀ :=
      ((ContinuousLinearMap.contDiff _).contDiffAt.comp q₀ hc3).of_le (by exact_mod_cast hj3)
    have h1 : ‖iteratedFDeriv ℝ j N q₀‖ ≤ n * ‖iteratedFDeriv ℝ j (fun q => D q * N q) q₀‖ := by
      rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
      rw [show (fun q => N q₀ - ContinuousLinearMap.mul ℝ 𝔸 (N q₀) (D q * N q)) =
        (fun _ => N q₀) - fun q => ContinuousLinearMap.mul ℝ 𝔸 (N q₀) (D q * N q) from rfl,
        iteratedFDeriv_sub_apply contDiffAt_const hcL, iteratedFDeriv_const_of_ne (by omega),
        Pi.zero_apply, zero_sub, norm_neg]
      refine ((ContinuousLinearMap.mul ℝ 𝔸 (N q₀)).norm_iteratedFDeriv_comp_left hc3
        (by exact_mod_cast hj3)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ 𝔸 _).trans (hN q₀ hq)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hn0)
    rw [← iteratedFDerivWithin_of_isOpen j hU hq]
    refine (norm_iteratedFDerivWithin_mul_le hDc hNc hU.uniqueDiffOn hq
      (by exact_mod_cast hj3)).trans ?_
    have hr : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp)]
    have h0 : ‖iteratedFDerivWithin ℝ 0 D U q₀‖ = 0 := by
      rw [norm_iteratedFDerivWithin_zero]; simp [hD]
    rw [h0, mul_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hij⟩ := Finset.mem_Icc.1 hi
    rw [iteratedFDerivWithin_of_isOpen i hU hq, iteratedFDerivWithin_of_isOpen (j - i) hU hq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (norm_nonneg _)
    have hMi : ContDiffAt ℝ i M q₀ :=
      (hM.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hij.trans hj3)
    rw [show D = M - fun _ => M q₀ from rfl, iteratedFDeriv_sub_apply hMi contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
    exact hMb q₀ hq i (Finset.mem_Icc.2 ⟨hi1, hij.trans hj3⟩)
  have hnT : ∀ a b : ℕ, a ≤ 4 → b ≤ 3 → n ^ a * T ^ b ≤ n ^ 4 * T ^ 3 := fun a b ha hb =>
    mul_le_mul (pow_le_pow_right₀ hn ha) (pow_le_pow_right₀ hT hb) (by positivity)
      (by positivity)
  refine ⟨by positivity, hNc, fun q hq j hj => ?_⟩
  have b0 : ‖iteratedFDeriv ℝ 0 N q‖ ≤ n := by rw [norm_iteratedFDeriv_zero]; exact hN q hq
  have b1 : ‖iteratedFDeriv ℝ 1 N q‖ ≤ n ^ 2 * T := by
    have h := key q hq 1 (by simp)
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul] at h
    refine h.trans ?_
    calc n * (T * ‖iteratedFDeriv ℝ 0 N q‖) ≤ n * (T * n) := by gcongr
      _ = _ := by ring
  have b2 : ‖iteratedFDeriv ℝ 2 N q‖ ≤ 3 * n ^ 3 * T ^ 2 := by
    have h := key q hq 2 (by simp)
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)] at h
    norm_num at h
    refine h.trans ?_
    have e1 : n ^ 2 * T ≤ n ^ 3 * T ^ 2 :=
      mul_le_mul (pow_le_pow_right₀ hn (by norm_num)) (le_self_pow₀ hT (by norm_num)) hT0
        (by positivity)
    have hb0 : ‖N q‖ ≤ n := hN q hq
    calc _ ≤ n * (2 * T * (n ^ 2 * T) + T * n) := by gcongr
      _ = 2 * (n ^ 3 * T ^ 2) + n ^ 2 * T := by ring
      _ ≤ _ := by linarith
  have b3 : ‖iteratedFDeriv ℝ 3 N q‖ ≤ 13 * n ^ 4 * T ^ 3 := by
    have h := key q hq 3 (by simp)
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by norm_num)] at h
    norm_num [show Nat.choose 3 2 = 3 by decide] at h
    refine h.trans ?_
    have hb0 : ‖N q‖ ≤ n := hN q hq
    have e1 := hnT 3 2 (by norm_num) (by norm_num)
    have e2 := hnT 2 1 (by norm_num) (by norm_num)
    rw [pow_one] at e2
    calc _ ≤ n * (3 * T * (3 * n ^ 3 * T ^ 2) + (3 * T * (n ^ 2 * T) + T * n)) := by gcongr
      _ = 9 * (n ^ 4 * T ^ 3) + 3 * (n ^ 3 * T ^ 2) + n ^ 2 * T := by ring
      _ ≤ _ := by linarith
  have h1 : 0 ≤ n ^ 4 * T ^ 3 := by positivity
  interval_cases j
  · refine b0.trans ?_
    have := hnT 1 0 (by norm_num) (by norm_num)
    rw [pow_one, pow_zero, mul_one] at this
    linarith
  · refine b1.trans ?_
    have := hnT 2 1 (by norm_num) (by norm_num)
    rw [pow_one] at this
    linarith
  · refine b2.trans ?_
    have := hnT 3 2 (by norm_num) (by norm_num)
    linarith
  · exact b3

end Inverse

section BaseState

variable {l : ℕ} [NeZero l]

private theorem fs_inv_smul {Y : ℝ} (hY : Y ≠ 0) {A : Matrix (Site l) (Site l) ℂ}
    (hA : IsUnit A.det) : ((Y : ℂ) • A)⁻¹ = ((Y⁻¹ : ℝ) : ℂ) • A⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ hA, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hY, Complex.ofReal_one, one_smul]

/-- The state of a base at a positive root is a positive solution. -/
theorem fixed_baseRoot {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) :
    RootState (baseData H0 E γ Y p ν) := by
  have hb : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hscale : fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
      (fun x => ν x / (Y : ℂ)) = (Y : ℂ) • fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν := by
    ext x z
    by_cases h : x = z
    · subst h
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp
    · simp [fieldPencil, h]
  have hsym : ∀ x z, respHam' H0 p.1 z x = respHam' H0 p.1 x z := fun x z => by
    have h1 := hH.1.apply x z
    have h2 : H0 z x = H0 x z := by
      rw [← h1]
      apply Complex.ext <;> simp [hH.2 z x]
    by_cases h : x = z
    · subst h; rfl
    · simp [respHam', h2, h, Ne.symm h]
  have hre : ∀ x z, (respHam' H0 p.1 x z).im = 0 := fun x z => by
    by_cases h : x = z
    · subst h; simp [respHam', hH.2 x x]
    · simp [respHam', h, hH.2 x z]
  refine ⟨by change 0 < Y ^ 2 * remVar γ p.2; positivity,
    by change 0 < 1 / (γ * Y); positivity, (Y : ℂ) • respHam' H0 p.1, Y * E, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · refine Matrix.IsHermitian.ext fun x z => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hsym x z, Complex.conj_eq_iff_im.2 (hre x z)]
  · intro x z
    rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hre x z, mul_zero]
  · change IsUnit (fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
      (fun x => ν x / (Y : ℂ))).det
    rw [hscale, Matrix.det_smul]
    exact IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hY')) hν.1
  · intro x
    change ν x / (Y : ℂ) = (fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
      (fun x => ν x / (Y : ℂ)))⁻¹ x x
    rw [hscale, fs_inv_smul hY.ne' hν.1, Matrix.smul_apply, smul_eq_mul, ← hν.2.1 x]
    push_cast
    field_simp
  · intro x
    change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hν.2.2 x) hY
  · change ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹ =
      (fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
        (fun x => ν x / (Y : ℂ)))⁻¹
    rw [hscale, fs_inv_smul hY.ne' hν.1]

open scoped Matrix.Norms.L2Operator

attribute [local instance 2000] rootBranch_matModule

/-- The diagonal part `Y(Z − βν)` of the shifted pencil. -/
def fixed_w (γ Y : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    Site l → ℂ := fun x => (Y : ℂ) * ((q.1 x : ℂ) - (remVar γ q.2 : ℂ) * ν q x)

/-- The shifted pencil `Y(H₀ + Z − E − β[ν]) − iv`. -/
def fixed_M (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y v : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) : Matrix (Site l) (Site l) ℂ :=
  ((Y : ℂ) • (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) -
    (Complex.I * (v : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) +
      rootBranch_dg (fixed_w γ Y ν q)

private theorem fs_dg (w : Site l → ℂ) : rootBranch_dg w = diagonal w := rfl

/-- The shifted resolvent of the base state is the inverse of the shifted pencil. -/
theorem fixed_G_eq {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y v : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) (hv : 0 ≤ v) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {q : (Site l → ℝ) × ℝ} (hν : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) (ν q)) :
    IsUnit (fixed_M H0 E γ Y v ν q) ∧
      fixed_G (baseData H0 E γ Y q (ν q)) v =
        Ring.inverse (fixed_M H0 E γ Y v ν q) := by
  have hR := fixed_baseRoot hH hγ hY hν
  have hG := fixed_res hR hv
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have e1 : (baseData H0 E γ Y q (ν q)).G⁻¹ =
      (Y : ℂ) • fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q) := by
    change (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q))⁻¹)⁻¹ = _
    rw [fs_inv_smul (inv_ne_zero hY.ne') (isUnit_nonsing_inv_det _ hν.1),
      nonsing_inv_nonsing_inv _ hν.1, inv_inv]
  have e : (baseData H0 E γ Y q (ν q)).G⁻¹ -
      (Complex.I * (v : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) = fixed_M H0 E γ Y v ν q := by
    rw [e1, fixed_M, fs_dg]
    ext x z
    by_cases h : x = z
    · subst h
      simp [fieldPencil, respHam', fixed_w]
      ring
    · simp [fieldPencil, respHam', h]
  have hdet : IsUnit (fixed_M H0 E γ Y v ν q).det := by
    rw [← e, isUnit_iff_ne_zero]
    intro h0
    have h1 := hG.2.2
    have h2 : fixed_G (baseData H0 E γ Y q (ν q)) v = 0 := by
      rw [fixed_G, Matrix.nonsing_inv_apply_not_isUnit _ (by rw [h0]; simp)]
    rw [h2, mul_zero] at h1
    exact zero_ne_one h1
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).2 hdet, ?_⟩
  rw [fixed_G, e, Matrix.nonsing_inv_eq_ringInverse]

private theorem fs_clm_iter {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (L : F' →L[ℝ] G') {f : E' → F'} {z : E'} (hf : ContDiffAt ℝ 2 f z) (m : Fin 2 → E') :
    iteratedFDeriv ℝ 2 (fun Z => L (f Z)) z m = L (iteratedFDeriv ℝ 2 f z m) := by
  have := L.iteratedFDeriv_comp_left hf (i := 2) le_rfl
  rw [show (fun Z => L (f Z)) = L ∘ f from rfl, this]
  rfl

private theorem fs_clm_fderiv {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (L : F' →L[ℝ] G') {f : E' → F'} {z : E'} (hf : ContDiffAt ℝ 2 f z) (e : E') :
    fderiv ℝ (fun Z => L (f Z)) z e = L (fderiv ℝ f z e) := by
  have := (L.hasFDerivAt.comp z (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [show (fun Z => L (f Z)) = L ∘ f from rfl, this]
  rfl

/-- The proj of a vector function. -/
private theorem fs_proj_fderiv {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → Site l → ℂ} {z : E'} (hf : ContDiffAt ℝ 2 f z) (e : E') (x : Site l) :
    fderiv ℝ f z e x = fderiv ℝ (fun Z => f Z x) z e :=
  (fs_clm_fderiv (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℂ) x) hf e).symm

private theorem fs_proj_iter {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → Site l → ℂ} {z : E'} (hf : ContDiffAt ℝ 2 f z) (m : Fin 2 → E') (x : Site l) :
    iteratedFDeriv ℝ 2 f z m x = iteratedFDeriv ℝ 2 (fun Z => f Z x) z m :=
  (fs_clm_iter (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℂ) x) hf m).symm

/-- The noise coefficients and the generator of the shifted resolvent `G^v`:
`n_jG^v = −G^v diag(p_j) G^v` and `𝓛G^v = G^vV^vG^v`. -/
theorem fixed_coeff {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y a C₀ 𝔟 v : ℝ} (hv : 0 ≤ v)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) :
    (∀ j a b, noiseCoef γ (fun q => fixed_G (baseData H0 E γ Y q (ν q)) v a b) p j =
      -(fixed_G (baseBranch H0 E γ Y ν p) v *
        diagonal (fixed_p (baseBranch H0 E γ Y ν p) j)
        * fixed_G (baseBranch H0 E γ Y ν p) v) a b) ∧
    ∀ a b, gen γ (fun q => fixed_G (baseData H0 E γ Y q (ν q)) v a b) p =
      (fixed_G (baseBranch H0 E γ Y ν p) v * fixed_V (baseBranch H0 E γ Y ν p) v *
        fixed_G (baseBranch H0 E γ Y ν p) v) a b := by
  have hcoef := fun j x => baseBranch_coeff hst j x
  obtain ⟨hRS, hγ, hY, -, ⟨hUo, hνc, hroot⟩, hp, -, -⟩ := hst
  set d := baseBranch H0 E γ Y ν p with hd
  set M := fixed_M H0 E γ Y v ν with hM
  set N : Matrix (Site l) (Site l) ℂ := Ring.inverse (M p) with hN
  obtain ⟨hunit, hGN⟩ := fixed_G_eq hRS hγ hY hv (hroot p hp)
  have hdG : fixed_G d v = N := hGN
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  set β := remVar γ p.2 with hβd
  have hνp : ContDiffAt ℝ 3 ν p := hνc.contDiffAt (hUo.mem_nhds hp)
  have hνx : ∀ x, ContDiffAt ℝ 3 (fun q => ν q x) p := fun x => contDiffAt_pi.1 hνp x
  have hev : ∀ᶠ q in nhds p, ∀ a b, fixed_G (baseData H0 E γ Y q (ν q)) v a b =
      rootBranch_entry a b (Ring.inverse (M q)) := by
    filter_upwards [hUo.mem_nhds hp] with q hq a b
    rw [(fixed_G_eq hRS hγ hY hv (hroot q hq)).2]; rfl
  -- the slice at fixed time
  have hsl : ContDiffAt ℝ 3 (fun Z : Site l → ℝ => (Z, p.2)) p.1 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hslt : Filter.Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (nhds p.1) (nhds p) :=
    hsl.continuousAt.tendsto
  have hνZ : ∀ x, ContDiffAt ℝ 3 (fun Z => ν (Z, p.2) x) p.1 := fun x =>
    ContDiffAt.comp p.1 (g := fun q => ν q x) (f := fun Z : Site l → ℝ => (Z, p.2)) (hνx x) hsl
  have hprj : ∀ x, ContDiffAt ℝ 3 (fun Z : Site l → ℝ => ((Z x : ℝ) : ℂ)) p.1 := fun x =>
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℝ)
      x)).contDiff).contDiffAt
  have hwx : ∀ x, ContDiffAt ℝ 3 (fun Z => fixed_w γ Y ν (Z, p.2) x) p.1 := fun x => by
    have h1 : ContDiffAt ℝ 3 (fun Z => (β : ℂ) * ν (Z, p.2) x) p.1 :=
      contDiffAt_const.mul (hνZ x)
    have h2 : ContDiffAt ℝ 3 (fun Z : Site l → ℝ =>
        (Y : ℂ) * ((Z x : ℂ) - (β : ℂ) * ν (Z, p.2) x)) p.1 :=
      contDiffAt_const.mul ((hprj x).sub h1)
    exact h2
  have hwZ : ContDiffAt ℝ 3 (fun Z => fixed_w γ Y ν (Z, p.2)) p.1 := contDiffAt_pi.2 hwx
  have hw2 := hwZ.of_le (m := 2) (by norm_num)
  have hMZ : ContDiffAt ℝ 3 (fun Z => M (Z, p.2)) p.1 :=
    contDiffAt_const.add ((rootBranch_dg (l := l)).contDiff.contDiffAt.comp p.1 hwZ)
  have hM2 := hMZ.of_le (m := 2) (by norm_num)
  have hNZ : ContDiffAt ℝ 2 (fun Z => Ring.inverse (M (Z, p.2))) p.1 :=
    fixed_inv_smooth (k := 2) hM2 hunit
  have hMfd : ∀ e, fderiv ℝ (fun Z => M (Z, p.2)) p.1 e =
      diagonal (fderiv ℝ (fun Z => fixed_w γ Y ν (Z, p.2)) p.1 e) := fun e => by
    rw [← fs_dg, ← fs_clm_fderiv rootBranch_dg hw2 e]
    simp only [hM, fixed_M]
    rw [fderiv_const_add]
  have hMit : ∀ m, iteratedFDeriv ℝ 2 (fun Z => M (Z, p.2)) p.1 m =
      diagonal (iteratedFDeriv ℝ 2 (fun Z => fixed_w γ Y ν (Z, p.2)) p.1 m) := fun m => by
    rw [← fs_dg, ← fs_clm_iter rootBranch_dg hw2 m]
    have h1 : ContDiffAt ℝ 2 (fun Z => rootBranch_dg (fixed_w γ Y ν (Z, p.2))) p.1 :=
      (rootBranch_dg (l := l)).contDiff.contDiffAt.comp p.1 hw2
    set K : Matrix (Site l) (Site l) ℂ := (Y : ℂ) • (H0 - (E : ℂ) • 1) -
      (Complex.I * (v : ℂ)) • 1 with hK
    rw [show (fun Z => M (Z, p.2)) = (fun _ => K) +
      fun Z => rootBranch_dg (fixed_w γ Y ν (Z, p.2)) from rfl,
      iteratedFDeriv_add_apply contDiffAt_const h1, iteratedFDeriv_const_of_ne (by norm_num)]
    simp
  have hs2 : ((Real.sqrt β : ℝ) : ℂ) * ((Real.sqrt β : ℝ) : ℂ) = (β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  have hdβ : d.β = Y ^ 2 * β := rfl
  have hdy : ∀ x, d.y x = (ν p x).im / Y := fun x => by
    change (ν p x / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  -- the first derivatives of the diagonal part
  have hw1 : ∀ j, ((Real.sqrt β : ℝ) : ℂ) •
      fderiv ℝ (fun Z => fixed_w γ Y ν (Z, p.2)) p.1 (Pi.single j 1) = fixed_p d j :=
    fun j => by
      funext x
      have h1 := (hcoef j x).1
      rw [noiseCoef] at h1
      rw [Pi.smul_apply, fs_proj_fderiv hw2, smul_eq_mul]
      have hd1 : fderiv ℝ (fun Z => fixed_w γ Y ν (Z, p.2) x) p.1 (Pi.single j 1) =
          (Y : ℂ) * ((if x = j then 1 else 0) -
            (β : ℂ) * fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 (Pi.single j 1)) := by
        set L : (Site l → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℝ) x) with hL
        set D := fderiv ℝ (fun Z => ν (Z, p.2) x) p.1 with hD
        have h0 : HasFDerivAt (fun Z => ν (Z, p.2) x) D p.1 :=
          ((hνZ x).differentiableAt (by norm_num)).hasFDerivAt
        have h2 : HasFDerivAt (fun Z : Site l → ℝ => (Y : ℂ) * (L Z - (β : ℂ) * ν (Z, p.2) x))
            ((Y : ℂ) • (L - (β : ℂ) • D)) p.1 :=
          (L.hasFDerivAt.sub (h0.const_mul (β : ℂ))).const_mul (Y : ℂ)
        have h4 : (fun Z => fixed_w γ Y ν (Z, p.2) x) = fun Z => (Y : ℂ) *
            (L Z - (β : ℂ) * ν (Z, p.2) x) := rfl
        rw [h4, h2.fderiv]
        change (Y : ℂ) * (((Pi.single j (1 : ℝ) : Site l → ℝ) x : ℂ) - (β : ℂ) * D _) = _
        congr 2
        rw [Pi.single_apply]; split_ifs <;> simp
      rw [hd1, fixed_p]
      have hsY : ((Real.sqrt d.β : ℝ) : ℂ) = (Y : ℂ) * ((Real.sqrt β : ℝ) : ℂ) := by
        rw [hdβ, Real.sqrt_mul (sq_nonneg Y), Real.sqrt_sq hY.le]; push_cast; ring
      have hby : ((d.β * d.y x : ℝ) : ℂ) = (Y : ℂ) * (β : ℂ) * (((ν p x).im : ℝ) : ℂ) := by
        rw [hdβ, hdy]; push_cast
        have : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
        field_simp
      rw [hby, hsY]
      split_ifs <;> linear_combination (-(Y : ℂ) * (β : ℂ)) * h1
  have hNe : ∀ a b, (fun Z => fixed_G (baseData H0 E γ Y (Z, p.2) (ν (Z, p.2))) v a b)
      =ᶠ[nhds p.1] fun Z => rootBranch_entry a b (Ring.inverse (M (Z, p.2))) := fun a b =>
    (hslt.eventually hev).mono fun Z hZ => hZ a b
  refine ⟨fun j a b => ?_, fun a b => ?_⟩
  · rw [noiseCoef, (hNe a b).fderiv_eq, fs_clm_fderiv _ hNZ,
      fixed_inv_fderiv (hMZ.differentiableAt (by norm_num)) hunit, hMfd, hdG, ← hw1 j]
    set D := fderiv ℝ (fun Z => fixed_w γ Y ν (Z, p.2)) p.1 (Pi.single j 1) with hD
    change ((Real.sqrt β : ℝ) : ℂ) * ((-(N * diagonal D * N) : Matrix (Site l) (Site l) ℂ) a b) = _
    rw [diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    change _ * (-((N * diagonal D * N) a b)) = -(((Real.sqrt β : ℝ) : ℂ) * (N * diagonal D * N) a b)
    ring
  · -- the time derivative
    have hst : ContDiffAt ℝ 3 (fun s : ℝ => (p.1, s)) p.2 := contDiffAt_const.prodMk contDiffAt_id
    have hstt : Filter.Tendsto (fun s : ℝ => (p.1, s)) (nhds p.2) (nhds p) :=
      hst.continuousAt.tendsto
    have hνs : ∀ x, ContDiffAt ℝ 3 (fun s => ν (p.1, s) x) p.2 := fun x =>
      ContDiffAt.comp p.2 (g := fun q => ν q x) (f := fun s : ℝ => (p.1, s)) (hνx x) hst
    have hβs : HasDerivAt (fun s => ((remVar γ s : ℝ) : ℂ)) (-(β : ℂ)) p.2 := by
      have h1 : HasDerivAt (fun s => remVar γ s) (γ * (Real.exp (-p.2) * -1)) p.2 :=
        ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
      have h2 := h1.ofReal_comp
      convert h2 using 1
      rw [hβd, remVar]
      push_cast
      ring
    set νs : Site l → ℂ := fun x => deriv (fun s => ν (p.1, s) x) p.2 with hνs'
    have hws : ∀ x, HasDerivAt (fun s => fixed_w γ Y ν (p.1, s) x)
        ((Y : ℂ) * ((β : ℂ) * ν p x - (β : ℂ) * νs x)) p.2 := fun x => by
      have h1 := ((hνs x).differentiableAt (by norm_num)).hasDerivAt
      have h2 := ((hβs.mul h1).const_sub ((p.1 x : ℝ) : ℂ)).const_mul (Y : ℂ)
      have h3 : HasDerivAt (fun s => fixed_w γ Y ν (p.1, s) x)
          ((Y : ℂ) * -(-(β : ℂ) * ν p x + (β : ℂ) * νs x)) p.2 := h2
      rwa [show (Y : ℂ) * -(-(β : ℂ) * ν p x + (β : ℂ) * νs x) =
        (Y : ℂ) * ((β : ℂ) * ν p x - (β : ℂ) * νs x) by ring] at h3
    have hwsv := hasDerivAt_pi.2 hws
    have hMs : HasDerivAt (fun s => M (p.1, s))
        (diagonal fun x => (Y : ℂ) * ((β : ℂ) * ν p x - (β : ℂ) * νs x)) p.2 := by
      have h1 := (rootBranch_dg (l := l)).hasFDerivAt.comp_hasDerivAt p.2 hwsv
      exact h1.const_add _
    have hNs : HasDerivAt (fun s => Ring.inverse (M (p.1, s)))
        (-(N * (diagonal fun x => (Y : ℂ) * ((β : ℂ) * ν p x - (β : ℂ) * νs x)) * N)) p.2 := by
      have h1 := fixed_inv_fderiv (M := fun s => M (p.1, s)) hMs.differentiableAt hunit 1
      have h2 : DifferentiableAt ℝ (fun s => Ring.inverse (M (p.1, s))) p.2 :=
        DifferentiableAt.comp (g := Ring.inverse) (f := fun s => M (p.1, s)) p.2
          (differentiableAt_inverse (𝕜 := ℝ) (x := M (p.1, p.2)) hunit) hMs.differentiableAt
      have h3 := h2.hasDerivAt
      rw [← fderiv_apply_one_eq_deriv, h1, fderiv_apply_one_eq_deriv, hMs.deriv] at h3
      exact h3
    have hNse : (fun s => fixed_G (baseData H0 E γ Y (p.1, s) (ν (p.1, s))) v a b)
        =ᶠ[nhds p.2] fun s => rootBranch_entry a b (Ring.inverse (M (p.1, s))) :=
      (hstt.eventually hev).mono fun s hs => hs a b
    have hderiv : deriv (fun s => fixed_G (baseData H0 E γ Y (p.1, s) (ν (p.1, s))) v a b)
        p.2 =
        (-(N * (diagonal fun x => (Y : ℂ) * ((β : ℂ) * ν p x - (β : ℂ) * νs x)) * N)) a b := by
      rw [hNse.deriv_eq]
      exact ((rootBranch_entry a b).hasFDerivAt.comp_hasDerivAt p.2 hNs).deriv
    -- the second derivatives
    set νj : Site l → Site l → ℂ := fun j x =>
      iteratedFDeriv ℝ 2 (fun Z => ν (Z, p.2) x) p.1 (fun _ => Pi.single j 1) with hνj
    have hwj : ∀ j, iteratedFDeriv ℝ 2 (fun Z => fixed_w γ Y ν (Z, p.2)) p.1
        (fun _ => Pi.single j 1) = fun x => -((Y : ℂ) * (β : ℂ)) * νj j x := fun j => by
      funext x
      rw [fs_proj_iter hw2]
      set L1 : (Site l → ℝ) →L[ℝ] ℂ := (Y : ℂ) • (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℝ) x)) with hL1
      set L2 : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (-((Y : ℂ) * (β : ℂ))) with hL2
      have h4 : (fun Z => fixed_w γ Y ν (Z, p.2) x) =
          (fun Z => L1 Z) + fun Z => L2 (ν (Z, p.2) x) := by
        funext Z
        simp only [fixed_w, hL1, hL2, Pi.add_apply]
        change _ = (Y : ℂ) * ((Z x : ℝ) : ℂ) + -((Y : ℂ) * (β : ℂ)) * ν (Z, p.2) x
        ring
      have hν2 := (hνZ x).of_le (m := 2) (by norm_num)
      have hL1z : iteratedFDeriv ℝ 2 (fun Z => L1 Z) p.1 (fun _ => Pi.single j 1) = 0 := by
        rw [iteratedFDeriv_two_apply]
        have : fderiv ℝ (fun Z => L1 Z) = fun _ => L1 := by funext Z; exact L1.hasFDerivAt.fderiv
        rw [this]; simp
      have hc1 : ContDiffAt ℝ 2 (fun Z => L1 Z) p.1 := L1.contDiff.contDiffAt
      have hc2 : ContDiffAt ℝ 2 (fun Z => L2 (ν (Z, p.2) x)) p.1 :=
        L2.contDiff.contDiffAt.comp p.1 hν2
      rw [h4, iteratedFDeriv_add_apply hc1 hc2]
      change iteratedFDeriv ℝ 2 (fun Z => L1 Z) p.1 _ +
        iteratedFDeriv ℝ 2 (fun Z => L2 (ν (Z, p.2) x)) p.1 _ = _
      rw [hL1z, zero_add, fs_clm_iter L2 hν2]
      rfl
    have hsec : ∀ j, ((β / 2 : ℝ) : ℂ) * iteratedFDeriv ℝ 2 (fun Z => fixed_G
        (baseData H0 E γ Y (Z, p.2) (ν (Z, p.2))) v a b) p.1 (fun _ => Pi.single j 1) =
        (N * (diagonal (fixed_p d j) * N * diagonal (fixed_p d j)) * N) a b +
          (N * (diagonal fun x => (Y : ℂ) * (β : ℂ) * (((β / 2 : ℝ) : ℂ) * νj j x)) * N) a b :=
      fun j => by
        rw [((hNe a b).iteratedFDeriv ℝ 2).eq_of_nhds, fs_clm_iter _ hNZ,
          fixed_inv_second hM2 hunit, hMfd, hMit, hwj, ← hw1 j]
        set D := fderiv ℝ (fun Z => fixed_w γ Y ν (Z, p.2)) p.1 (Pi.single j 1) with hD
        change ((β / 2 : ℝ) : ℂ) * (((2 : ℝ) • (N * diagonal D * N * diagonal D * N) -
          N * (diagonal fun x => -((Y : ℂ) * (β : ℂ)) * νj j x) * N) a b) = _
        have e1 : (diagonal fun x => -((Y : ℂ) * (β : ℂ)) * νj j x) =
            (-((Y : ℂ) * (β : ℂ))) • diagonal (νj j) := by rw [← diagonal_smul]; rfl
        have e2 : (diagonal fun x => (Y : ℂ) * (β : ℂ) * (((β / 2 : ℝ) : ℂ) * νj j x)) =
            ((Y : ℂ) * (β : ℂ) * ((β / 2 : ℝ) : ℂ)) • diagonal (νj j) := by
          rw [← diagonal_smul]; congr 1; funext x; simp; ring
        rw [e1, e2, diagonal_smul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hs2, Complex.real_smul]
        push_cast
        ring
    rw [gen, hderiv, Finset.mul_sum, Finset.sum_congr rfl fun j _ => hsec j,
      Finset.sum_add_distrib, hdG]
    have hgν : ∀ x, νs x + ((β / 2 : ℝ) : ℂ) * ∑ j, νj j x = (((ν p x).im : ℝ) : ℂ) * d.v x :=
      fun x => (hcoef 0 x).2
    have hVe : fixed_V d v = (∑ j, diagonal (fixed_p d j) * N *
        diagonal (fixed_p d j)) -
        (diagonal fun x => (Y : ℂ) * ((β : ℂ) * ν p x - (β : ℂ) * νs x)) +
        ∑ j, diagonal fun x => (Y : ℂ) * (β : ℂ) * (((β / 2 : ℝ) : ℂ) * νj j x) := by
      rw [fixed_V, hdG, sub_add]
      congr 1
      have : ∑ j, (diagonal fun x => (Y : ℂ) * (β : ℂ) * (((β / 2 : ℝ) : ℂ) * νj j x)) =
          diagonal fun x => (Y : ℂ) * (β : ℂ) * (((β / 2 : ℝ) : ℂ) * ∑ j, νj j x) := by
        ext x z
        rw [Matrix.sum_apply]
        by_cases h : x = z
        · subst h; simp [Finset.mul_sum]
        · simp [h]
      rw [this]
      ext x z
      by_cases h : x = z
      swap
      · simp [h]
      subst h
      simp only [Matrix.sub_apply, diagonal_apply_eq]
      have h1 := hgν x
      have h2 : (d.β : ℂ) * d.ν x = (Y : ℂ) * (β : ℂ) * ν p x := by
        rw [hdβ]
        change _ * (ν p x / (Y : ℂ)) = _
        have : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
        push_cast
        field_simp
      have hby : ((d.β * d.y x : ℝ) : ℂ) = (Y : ℂ) * (β : ℂ) * (((ν p x).im : ℝ) : ℂ) := by
        rw [hdβ, hdy]; push_cast
        have : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
        field_simp
      rw [h2, hby]
      linear_combination ((Y : ℂ) * (β : ℂ)) * h1
    rw [hVe, ← Matrix.sum_apply, ← Matrix.sum_apply]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum,
      Finset.sum_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    ring

end BaseState

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem fs_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `c` multiplies the cap by `c`. -/
private theorem fs_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T c : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hc : 0 ≤ c) (hL : ‖L‖ ≤ c) :
    branchStep_cap U (fun q => L (f q)) (c * T) := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  refine ⟨mul_nonneg hc hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  exact mul_le_mul hL (hfb q hq j hj) (norm_nonneg _) hc

/-- The cap of a sum. -/
private theorem fs_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a finite sum. -/
private theorem fs_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := fs_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

end Caps

section Cap

variable {l : ℕ} [NeZero l]

open scoped Matrix.Norms.L2Operator

attribute [local instance 2000] rootBranch_matModule

private theorem fs_l2_le {A : Matrix (Site l) (Site l) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : OpNormLe A c) : ‖A‖ ≤ c := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa using h (WithLp.ofLp x)

/-- The entries of the shifted resolvents have derivatives of order at most `3` bounded by a power
of the primitive cap. -/
theorem fixed_cap {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y V T v : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) (hVY : V⁻¹ ≤ Y) (hYV : Y ≤ V) (hlV : (l : ℝ) ^ 2 ≤ V) (hv : 0 ≤ v)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => fixed_G (baseData H0 E γ Y q (ν q)) v a b)
      (12282192 * T ^ 17) := by
  have hU := h.isOpen
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hT0 : 0 < T := by linarith
  have hV0 : 0 < V := by linarith
  have hVT : V ≤ T := (le_self_pow₀ hV1 two_ne_zero).trans h.sq_le
  have hcard : (Fintype.card (Site l) : ℝ) ≤ V := by
    have : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      simp [Site, Fintype.card_prod, ZMod.card, sq]
    rw [this]; exact hlV
  -- the entries of `βν`
  have hbC : branchStep_cap U (fun q => ((remVar γ q.2 : ℝ) : ℂ)) T := by
    have := fs_cap_clm hU h.cap_beta Complex.ofRealCLM zero_le_one
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp)
    rwa [one_mul] at this
  have hbν : ∀ x, branchStep_cap U (fun q => ((remVar γ q.2 : ℝ) : ℂ) * ν q x) (8 * T * T) :=
    fun x => be_cap_mul hU hbC (h.cap_nu x)
  set S : Site l → ℂ →L[ℝ] Matrix (Site l) (Site l) ℂ := fun x =>
    (rootBranch_dg (l := l)).comp (ContinuousLinearMap.single ℝ (fun _ : Site l => ℂ) x) with hS
  have hSn : ∀ x, ‖S x‖ ≤ 1 := fun x => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun z => by
      change ‖(diagonal (Pi.single x z) : Matrix (Site l) (Site l) ℂ)‖ ≤ _
      rw [Matrix.l2_opNorm_diagonal, one_mul, Pi.norm_single]
  have hsum : ∀ w : Site l → ℂ, ∑ x, S x (w x) = diagonal w := fun w => by
    have h1 : ∑ x, S x (w x) = rootBranch_dg (∑ x, Pi.single x (w x)) := by
      rw [map_sum]; rfl
    rw [h1, Finset.univ_sum_single]; rfl
  have hB : branchStep_cap U (fun q => ∑ x, S x (((remVar γ q.2 : ℝ) : ℂ) * ν q x))
      ((Finset.univ : Finset (Site l)).card * (1 * (8 * T * T))) :=
    fs_cap_sum hU Finset.univ fun x _ => fs_cap_clm hU (hbν x) (S x) zero_le_one (hSn x)
  set Yc : Matrix (Site l) (Site l) ℂ →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    ContinuousLinearMap.mul ℝ _ ((Y : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) with hYc
  have hYcn : ‖Yc‖ ≤ Y := by
    refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ _ _).trans ?_
    refine fs_l2_le hY.le fun x => le_of_eq ?_
    simp only [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  have hYB := fs_cap_clm hU hB Yc hY.le hYcn
  -- the linear part
  set Lz : (Site l → ℝ) × ℝ →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    Yc.comp ((rootBranch_dg (l := l)).comp
    (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ))) with hLz
  have hLzn : ‖Lz‖ ≤ Y := ContinuousLinearMap.opNorm_le_bound _ hY.le fun q => by
    refine (Yc.le_opNorm _).trans (mul_le_mul hYcn ?_ (norm_nonneg _) hY.le)
    change ‖(diagonal (fun z => ((q.1 z : ℝ) : ℂ)) : Matrix (Site l) (Site l) ℂ)‖ ≤ ‖q‖
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z => ?_
    rw [Complex.norm_real]
    exact (norm_le_pi_norm q.1 z).trans (norm_fst_le q)
  set K : Matrix (Site l) (Site l) ℂ := (Y : ℂ) • (H0 - (E : ℂ) • 1) -
    (Complex.I * (v : ℂ)) • 1 with hK
  set M := fixed_M H0 E γ Y v ν with hM
  have hMe : M = fun q => K + (Lz q - Yc (∑ x, S x (((remVar γ q.2 : ℝ) : ℂ) * ν q x))) := by
    funext q
    rw [hsum]
    change K + diagonal (fixed_w γ Y ν q) = K + (((Y : ℂ) • 1) *
      diagonal (fun z => ((q.1 z : ℝ) : ℂ)) - ((Y : ℂ) • 1) * diagonal _)
    rw [Matrix.smul_mul, Matrix.smul_mul, one_mul, one_mul, ← diagonal_smul, ← diagonal_smul,
      diagonal_sub]
    congr 3
    funext z
    simp only [fixed_w, Pi.smul_apply, smul_eq_mul]; ring
  have hLzc : ContDiff ℝ 3 fun q => Lz q := Lz.contDiff
  have hMc : ContDiffOn ℝ 3 M U := by
    rw [hMe]; exact contDiffOn_const.add (hLzc.contDiffOn.sub hYB.2.1)
  have hcU : ((Finset.univ : Finset (Site l)).card : ℝ) ≤ V := by
    rw [Finset.card_univ]; exact hcard
  have hMb : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j M q‖ ≤ 9 * T ^ 3 := by
    intro q hq j hj
    obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.1 hj
    have hj3' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj3
    have c1 : ContDiffAt ℝ j (fun q => Lz q) q := (hLzc.contDiffAt).of_le hj3'
    have c2 := (hYB.2.1.contDiffAt (hU.mem_nhds hq)).of_le hj3'
    have c3 : ContDiffAt ℝ j ((fun q => Lz q) -
        fun q => Yc (∑ x, S x (((remVar γ q.2 : ℝ) : ℂ) * ν q x))) q := c1.sub c2
    have c0 : ContDiffAt ℝ j (fun _ : (Site l → ℝ) × ℝ => K) q := contDiffAt_const
    have hL : ‖iteratedFDeriv ℝ j (fun q => Lz q) q‖ ≤ Y := by
      rcases eq_or_lt_of_le hj1 with h1 | h1
      · subst h1
        rw [norm_iteratedFDeriv_one, show (fun q => Lz q) = ⇑Lz from rfl, Lz.fderiv]
        exact hLzn
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun q => Lz q) = fun _ => Lz from
          funext fun z => Lz.fderiv, iteratedFDeriv_const_of_ne (by omega)]
        simpa using hY.le
    rw [hMe, show (fun q => K + (Lz q - Yc (∑ x, S x (((remVar γ q.2 : ℝ) : ℂ) * ν q x)))) =
      (fun _ => K) + ((fun q => Lz q) -
        fun q => Yc (∑ x, S x (((remVar γ q.2 : ℝ) : ℂ) * ν q x))) from rfl,
      iteratedFDeriv_add_apply c0 c3, iteratedFDeriv_sub_apply c1 c2,
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
    refine (norm_sub_le _ _).trans ((add_le_add hL (hYB.2.2 q hq j hj3)).trans ?_)
    have h2 : Y * ((Finset.univ : Finset (Site l)).card * (1 * (8 * T * T))) ≤ 8 * T ^ 3 := by
      calc _ ≤ V * (V * (1 * (8 * T * T))) := by gcongr
        _ = 8 * (V ^ 2) * T ^ 2 := by ring
        _ ≤ 8 * T * T ^ 2 := by have := h.sq_le; gcongr
        _ = _ := by ring
    have h3 : Y ≤ T ^ 3 := (hYV.trans hVT).trans (le_self_pow₀ hT1 (by norm_num))
    linarith
  have hu : ∀ q ∈ U, IsUnit (M q) := fun q hq =>
    (fixed_G_eq hH hγ hY hv (h.root q hq)).1
  have hN : ∀ q ∈ U, ‖Ring.inverse (M q)‖ ≤ 6 * T ^ 2 := fun q hq => by
    rw [← (fixed_G_eq hH hγ hY hv (h.root q hq)).2]
    have hR := fixed_baseRoot hH hγ hY (h.root q hq)
    have hb₀ : 0 < (6 * V ^ 3)⁻¹ := by positivity
    have h1 := fixed_res_op (fixed_res hR hv) hb₀ fun x => by
      have hy : (baseData H0 E γ Y q (ν q)).β * (baseData H0 E γ Y q (ν q)).y x =
          Y * remVar γ q.2 * (ν q x).im := by
        change Y ^ 2 * remVar γ q.2 * (ν q x / (Y : ℂ)).im = _
        rw [Complex.div_ofReal_im]; field_simp
      rw [hy]
      have h2 := (h.field q hq x).2
      have h3 := h.beta_lo q hq
      calc (6 * V ^ 3)⁻¹ = V⁻¹ * (3 * V)⁻¹ * (2 * V)⁻¹ := by field_simp; norm_num
        _ ≤ Y * remVar γ q.2 * (ν q x).im := by
            have h4 : 0 ≤ remVar γ q.2 := le_trans (by positivity) h3
            exact mul_le_mul (mul_le_mul hVY h3 (by positivity) hY.le) h2 (by positivity)
              (mul_nonneg hY.le h4)
        _ ≤ _ := by linarith
    rw [inv_inv] at h1
    refine (fs_l2_le (by positivity) h1).trans ?_
    have h4 : V ^ 3 ≤ V ^ 4 := pow_le_pow_right₀ hV1 (by norm_num)
    have h5 : V ^ 4 ≤ T ^ 2 := by
      calc V ^ 4 = (V ^ 2) ^ 2 := by ring
        _ ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h.sq_le 2
    linarith
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT1
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT1
  have hinv := fixed_inv_cap hU (by linarith : 1 ≤ 9 * T ^ 3) (by linarith : 1 ≤ 6 * T ^ 2)
    hMc hMb hu hN
  have he := fs_cap_clm hU hinv (rootBranch_entry a b) zero_le_one
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => by
      rw [one_mul]
      change ‖M a b‖ ≤ ‖M‖
      have h1 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 (Pi.single b (1 : ℂ)))
      have h2 : ‖(WithLp.toLp 2 (Pi.single b (1 : ℂ)) : EuclideanSpace ℂ (Site l))‖ = 1 := by
        simp
      rw [h2, mul_one] at h1
      refine le_trans ?_ h1
      have h3 := PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ Pi.single b (1 : ℂ)) :
        EuclideanSpace ℂ (Site l)) a
      simpa using h3)
  refine be_cap_mono (fs_cap_congr hU he fun q hq => ?_) (le_of_eq (by ring))
  rw [(fixed_G_eq hH hγ hY hv (h.root q hq)).2]; rfl

end Cap

section Expand

variable {l : ℕ} [NeZero l]

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem fs_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

omit [NeZero l] in
/-- The step variance `β_s − β_{s'}` against `β_sΔs`, `β_s = γe^{−s}`. -/
private theorem fs_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := fs_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem fs_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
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

/-- Second-order expansion of one entry of `F` over a step `p → p'` inside a convex open set on
which the entry is `C³` with second and third derivatives at most `K`. -/
private theorem fs_expand {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {W : Set ((Site l → ℝ) × ℝ)} {p p' : (Site l → ℝ) × ℝ} {γ K K' : ℝ} (hγ : 0 ≤ γ)
    (hWo : IsOpen W) (hWc : Convex ℝ W) (hpW : p ∈ W) (hp'W : p' ∈ W) (hs : p.2 ≤ p'.2)
    (hs1 : p'.2 - p.2 ≤ 1) (a b : Site l) (hFd : ContDiffOn ℝ 3 (fun q => F q a b) W)
    (hFb : ∀ r ∈ W, ‖iteratedFDeriv ℝ 2 (fun q => F q a b) r‖ ≤ K ∧
      ‖iteratedFDeriv ℝ 3 (fun q => F q a b) r‖ ≤ K)
    (hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * K ≤ K') :
    ‖F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p a b -
        (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y a b) -
        ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p a b *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
          (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * (comparisonStep_quad F p a b).trace)‖ ≤
      K' * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  have hv := fs_var γ hs hγ
  have ht := branch_step_taylor (X := fun q => F q a b) (W := W) (p := p) (q := p') (γ := γ)
    (K := K) (v := remVar γ p.2 - remVar γ p'.2) hWo hWc hFd hpW hp'W hFb hγ
    (sub_nonneg.mpr hs) hs1 hv
  set dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ) with hdZ
  have e4 : fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) =
      ∑ y, dZ y * comparisonStep_lin F p y a b := by
    conv_lhs => rw [← Finset.univ_sum_single (p'.1 - p.1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y ((p'.1 - p.1) y) = (p'.1 y - p.1 y) • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
    rfl
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => p'.1 - p.1) =
      dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ) := by
    rw [iteratedFDeriv_two_apply, fs_bilin]
    simp only [dotProduct, mulVec, Finset.mul_sum, comparisonStep_quad, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dZ]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    simp only [Pi.sub_apply]
    push_cast
    ring
  have e6 : (comparisonStep_quad F p a b).trace = ∑ y, iteratedFDeriv ℝ 2
      (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, comparisonStep_quad, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  have e3 : genM γ F p a b = gen γ (fun q => F q a b) p := rfl
  have hR : 0 ≤ ‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ) := by
    have := Real.rpow_nonneg (sub_nonneg.mpr hs) (3 / 2 : ℝ)
    positivity
  rw [e3, ← e4, e6]
  rw [e5] at ht
  have key : F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => F q a b) p -
      fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) -
      ((1 / 2 : ℂ) * (dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ)) -
        (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
          (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1)) =
      F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => F q a b) p -
        fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) -
        (1 / 2 : ℂ) * (dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ) -
          ((remVar γ p.2 - remVar γ p'.2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
            (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1)) := by
    push_cast
    ring
  rw [key]
  exact ht.trans (mul_le_mul_of_nonneg_right hK hR)

end Expand

/-! ### The node expansion -/

section Node

variable {l : ℕ} [NeZero l]

/-- The continuation branch of a node from its realized root. -/
def fixed_nu (H0 : Matrix (Site l) (Site l) ℂ) (E γ ρ : ℝ) (ν₀ : Site l → ℂ)
    (q : (Site l → ℝ) × ℝ) : Site l → ℂ :=
  (baseStep H0 E γ ρ q ν₀).getD 0

/-- The ball `{‖Z' − Z‖ + |s' − s| < r}` of a node. -/
def fixed_ball (r : ℝ) (p : (Site l → ℝ) × ℝ) : Set ((Site l → ℝ) × ℝ) :=
  {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r}

/-- One step of the grid from a node `p` with root `ν₀`: with constants depending only on `C₀`,
the continuation is a branch at the node, the shifted resolvents have derivatives of order at most
three bounded by a power of `V`, and their entries satisfy the second-order expansion of the
step. -/
theorem fixed_node (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ C₁ A₁ : ℝ, 1000 * C₀ ≤ C₁ ∧ 18 ≤ A₁ ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y V ρ : ℝ)
      (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    RealSym H0 → 0 < γ → 0 < Y → V⁻¹ ≤ Y → Y ≤ V →
    (l : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) C₀ →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) →
    (∃ U : Set ((Site l → ℝ) × ℝ), IsBranch' H0 E γ (fixed_nu H0 E γ ρ ν₀) U ∧ p ∈ U) ∧
    fixed_nu H0 E γ ρ ν₀ p = ν₀ ∧ p ∈ fixed_ball (1 / C₁ * V ^ (-A₁) * ρ) p ∧
    IsOpen (fixed_ball (1 / C₁ * V ^ (-A₁) * ρ) p) ∧
    Convex ℝ (fixed_ball (1 / C₁ * V ^ (-A₁) * ρ) p) ∧
    (∀ q ∈ fixed_ball (1 / C₁ * V ^ (-A₁) * ρ) p,
      baseStep H0 E γ ρ q ν₀ = some (fixed_nu H0 E γ ρ ν₀ q) ∧
        ∀ x, ‖fixed_nu H0 E γ ρ ν₀ q x - ν₀ x‖ ≤ ρ / 2) ∧
    ∀ v : ℝ, 0 ≤ v → ∀ a b : Site l,
      branchStep_cap (fixed_ball (1 / C₁ * V ^ (-A₁) * ρ) p)
        (fun q => baseObsFn H0 E γ Y ρ (fun d => fixed_G d v) ν₀ q a b) (C₁ * V ^ A₁) ∧
      ∀ p' : (Site l → ℝ) × ℝ, p.2 ≤ p'.2 →
        ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ →
        let F := baseObsFn H0 E γ Y ρ (fun d => fixed_G d v) ν₀
        let H := comparisonStep_quad F p a b
        let dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)
        ‖F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p a b -
            (∑ y, dZ y * comparisonStep_lin F p y a b) -
            ((1 / 2 : ℂ) * (dZ ⬝ᵥ (H *ᵥ dZ)) -
              (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * H.trace)‖ ≤
          C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch C₀ hC₀
  set c0 : ℝ := 12282192 * (Cd + 16) ^ 17 with hc0d
  have hc0 : 0 ≤ c0 := by positivity
  set C₁ : ℝ := 3 * c0 + 1000 * C₀ with hC₁
  set A₁ : ℝ := 3 + (A + 2) * (17 : ℕ) + 18 with hA₁
  have hAM : 0 ≤ (A + 2) * (17 : ℕ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hC₁1 : 1 ≤ C₁ := by linarith
  refine ⟨C₁, A₁, by linarith, by linarith, ?_⟩
  intro l _ H0 E γ Y V ρ p ν₀ hH hγ hY hVY hYV hlV hβV hroot hinv hcap hρ hρle
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ (by exact_mod_cast hl1)).trans hlV
  have hV0 : 0 < V := by linarith
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := by
    have : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      simp [Site, Fintype.card_prod, ZMod.card, sq]
    rw [this]; exact hlV
  have hr1 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ 1 / 1000 := by
    have h1 : 1 / (1000 * C₀) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    calc _ ≤ 1 / 1000 * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 1000 := mul_one _
  have hρ1 : ρ ≤ 1 / 1000 := hρle.trans hr1
  have hρV : ρ ≤ V⁻¹ := by
    refine hρle.trans ?_
    have h1 : 1 / (1000 * C₀) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    calc _ ≤ 1 * V⁻¹ := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = V⁻¹ := one_mul _
  obtain ⟨hbranch, hpU, hνp, hstepU, hinvU, hderU⟩ :=
    hbr l H0 E γ V ρ p ν₀ hH hγ hlV hβV hroot hinv hcap hρ hρle
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ} with hU
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := fun q hq => by
    have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := hq
    have h2 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ ≤ 1 / 1000 * (1 / 1000) :=
      mul_le_mul hr1 hρ1 hρ.le (by norm_num)
    linarith [norm_nonneg (q.1 - p.1)]
  obtain ⟨hP, hβ2⟩ := be_prim hH hγ hlV hβV hroot hcap hρV hCd hA hbranch hds
    (fun q hq => (hstepU q hq).2) (fun q hq j hj => hderU q hq j hj)
  set T : ℝ := (Cd + 16) * V ^ (A + 2) with hT
  have hT0 : 0 ≤ T := by positivity
  set r : ℝ := 1 / C₁ * V ^ (-A₁) * ρ with hr
  have hr0 : 0 < r := by positivity
  have hrU : r ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hρ.le
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hr1' : r ≤ 1 := by
    have h1 : 1 / C₁ ≤ 1 := by rw [div_le_one (by positivity)]; exact hC₁1
    have h2 : V ^ (-A₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
    have h3 : 1 / C₁ * V ^ (-A₁) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    calc r ≤ 1 * (1 / 1000) := mul_le_mul h3 hρ1 hρ.le zero_le_one
      _ ≤ 1 := by norm_num
  obtain ⟨hWo, hWc, -⟩ := be_W p r
  have hWU : fixed_ball r p ⊆ U := fun q hq => by
    have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < r := hq
    exact lt_of_lt_of_le h1 hrU
  have hpW : p ∈ fixed_ball r p := by
    simp only [fixed_ball, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  refine ⟨⟨U, hbranch, hpU⟩, hνp, hpW, hWo, hWc, fun q hq => hstepU q (hWU hq), fun v hv a b => ?_⟩
  have hc := fixed_cap hH hγ hY hVY hYV hlV hv hP a b
  have hTM : T ^ 17 = (Cd + 16) ^ 17 * V ^ ((A + 2) * (17 : ℕ)) := by
    rw [hT, mul_pow, ← Real.rpow_mul_natCast hV0.le]
  have hVA : V ^ ((A + 2) * (17 : ℕ)) ≤ V ^ A₁ :=
    Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hKle : 12282192 * T ^ 17 ≤ C₁ * V ^ A₁ := by
    calc 12282192 * T ^ 17 = c0 * V ^ ((A + 2) * (17 : ℕ)) := by rw [hTM]; ring
      _ ≤ C₁ * V ^ A₁ := mul_le_mul (by linarith) hVA (by positivity) (by linarith)
  refine ⟨⟨by positivity, hc.2.1.mono hWU,
    fun q hq j hj => (hc.2.2 q (hWU hq) j hj).trans hKle⟩, ?_⟩
  intro p' hs hball F H dZ
  have hp'W : p' ∈ fixed_ball r p := by
    simp only [fixed_ball, Set.mem_ofPred_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    exact hball
  have hs1 : p'.2 - p.2 ≤ 1 := by
    have := norm_nonneg (p'.1 - p.1)
    linarith
  have hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (12282192 * T ^ 17) ≤
      C₁ * V ^ A₁ := by
    have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ.le (Real.exp_pos _).le
    have h1 : 2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2 ≤ 3 * V ^ 3 := by
      have : (Fintype.card (Site l) : ℝ) * remVar γ p.2 ≤ V * V ^ 2 :=
        mul_le_mul hN hβ2 hβ0 hV0.le
      have h3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
      have h4 : V * V ^ 2 = V ^ 3 := by ring
      linarith
    have hVe : V ^ 3 * V ^ ((A + 2) * (17 : ℕ)) = V ^ (3 + (A + 2) * (17 : ℕ)) := by
      rw [show V ^ 3 = V ^ (3 : ℝ) from (Real.rpow_natCast V 3).symm, ← Real.rpow_add hV0]
    have hVA' : V ^ (3 + (A + 2) * (17 : ℕ)) ≤ V ^ A₁ :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    calc _ ≤ (3 * V ^ 3) * (12282192 * T ^ 17) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (3 * c0) * (V ^ 3 * V ^ ((A + 2) * (17 : ℕ))) := by rw [hTM]; ring
      _ = (3 * c0) * V ^ (3 + (A + 2) * (17 : ℕ)) := by rw [hVe]
      _ ≤ C₁ * V ^ A₁ := mul_le_mul (by linarith) hVA' (by positivity) (by linarith)
  exact fs_expand (F := F) hγ.le hWo hWc hpW hp'W hs hs1 a b (hc.2.1.mono hWU)
    (fun r hr => ⟨hc.2.2 r (hWU hr) 2 (by simp), hc.2.2 r (hWU hr) 3 (by simp)⟩) hK

end Node

end Anderson2D.Stage
