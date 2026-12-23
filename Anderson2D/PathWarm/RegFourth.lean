module

public import Anderson2D.PathWarm.Defs
public import Anderson2D.PathWarm.RegRoot
public import Anderson2D.Free.Kernel
public import Anderson2D.Free.Central

/-!
# The initial fourth moment on the regular part

(19.7) [ts:reg-fourth]: on `e₀/2 ≤ |E| ≤ 4 − κ/2` the free initial fourth moment satisfies
`J(0) ≤ C(1 + log 𝔪)`, from the decay (5.2) of the free kernel.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Fourier Anderson2D.Free Anderson2D.Evol

noncomputable section

namespace Anderson2D.PathWarm

open MeasureTheory Set
open scoped Real ContDiff

/-! ### A smooth partition of the torus by one chart -/

/-- The cutoff of the chart of half-width `3π/2` in the variable `s = p/(3π/2)`:
`H(3/2 − 3s/2) H(3/2 + 3s/2)` with the smooth step `H`. It equals `1` for `|s| ≤ 1/3` and
vanishes for `|s| ≥ 1`; it is the cutoff of the chart integral (12.5) [fr:chart]. -/
def reg_cut (s : ℝ) : ℝ :=
  Real.smoothTransition (3 / 2 - 3 / 2 * s) * Real.smoothTransition (3 / 2 + 3 / 2 * s)

private lemma reg_cut_contDiff : ContDiff ℝ ∞ reg_cut := by
  unfold reg_cut
  exact (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

private lemma reg_cut_eq_zero {s : ℝ} (hs : 1 ≤ |s|) : reg_cut s = 0 := by
  unfold reg_cut
  rcases le_abs'.mp hs with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := 3 / 2 + 3 / 2 * s) (by linarith), mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 3 / 2 - 3 / 2 * s) (by linarith), zero_mul]

/-- The smooth step `H` satisfies `H(u) + H(1 − u) = 1`. -/
private lemma step_add_one_sub (u : ℝ) :
    Real.smoothTransition u + Real.smoothTransition (1 - u) = 1 := by
  have hd := Real.smoothTransition.pos_denom u
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - u)) (expNegInvGlue u), ← add_div,
    div_self hd.ne']

/-- The cutoff at `p = x` and at `p = x − 2π` add up to `1` for `0 ≤ x ≤ 2π`: one chart is a
partition of unity of the torus. -/
private lemma reg_cut_add_translate {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2 * π) :
    reg_cut (x / (3 * π / 2)) + reg_cut ((x - 2 * π) / (3 * π / 2)) = 1 := by
  have hπ := Real.pi_pos
  have hx : x / π ≤ 2 := by rw [div_le_iff₀ hπ]; linarith
  have hx0 : 0 ≤ x / π := div_nonneg h0 hπ.le
  have e1 : 3 / 2 * (x / (3 * π / 2)) = x / π := by field_simp
  have e2 : 3 / 2 * ((x - 2 * π) / (3 * π / 2)) = x / π - 2 := by field_simp
  unfold reg_cut
  rw [e1, e2, Real.smoothTransition.one_of_one_le (x := 3 / 2 + x / π) (by linarith),
    Real.smoothTransition.one_of_one_le (x := 3 / 2 - (x / π - 2)) (by linarith), mul_one, one_mul]
  have := step_add_one_sub (3 / 2 - x / π)
  rwa [show (1 : ℝ) - (3 / 2 - x / π) = 3 / 2 + (x / π - 2) by ring] at this

/-- One period of a periodic continuous function as one chart integral:
`∫_0^{2π} g = (3π/2) ∫_{−1}^{1} χ(s) g((3π/2) s) ds` with the cutoff `χ` of the chart. -/
private lemma reg_unfold_one {g : ℝ → ℂ} (hg : Continuous g) (hper : ∀ x, g (x + 2 * π) = g x) :
    ∫ a in (0 : ℝ)..2 * π, g a =
      ((3 * π / 2 : ℝ) : ℂ) * ∫ s in (-1 : ℝ)..1, (reg_cut s : ℂ) * g (3 * π / 2 * s) := by
  have hπ := Real.pi_pos
  set w : ℝ := 3 * π / 2 with hw
  have hw0 : 0 < w := by positivity
  set F : ℝ → ℂ := fun a => (reg_cut (a / w) : ℂ) * g a with hF
  have hFc : Continuous F :=
    (Complex.continuous_ofReal.comp (reg_cut_contDiff.continuous.comp
      (continuous_id.div_const w))).mul hg
  have hFz : ∀ a, w ≤ |a| → F a = 0 := fun a ha => by
    have : 1 ≤ |a / w| := by rw [abs_div, abs_of_pos hw0, le_div_iff₀ hw0]; linarith
    simp [hF, reg_cut_eq_zero this]
  have h1 : ∫ s in (-1 : ℝ)..1, (reg_cut s : ℂ) * g (w * s) = w⁻¹ • ∫ a in -w..w, F a := by
    have := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1) F hw0.ne'
    rw [mul_neg, mul_one] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hF]
    rw [mul_div_cancel_left₀ _ hw0.ne']
  have h2 : ∫ a in -w..w, F a = ∫ a in (-(2 * π))..2 * π, F a := by
    have hint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hFc.intervalIntegrable a b
    have l : ∫ a in (-(2 * π))..-w, F a = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
      · simp
      · intro a ha
        rw [Set.uIcc_of_le (by linarith)] at ha
        exact hFz a (by rw [abs_of_nonpos (by linarith [ha.2])]; linarith [ha.2])
    have r : ∫ a in w..2 * π, F a = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
      · simp
      · intro a ha
        rw [Set.uIcc_of_le (by linarith)] at ha
        exact hFz a (by rw [abs_of_nonneg (by linarith [ha.1])]; linarith [ha.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-(2 * π)) (-w))
      (hint (-w) (2 * π)), l, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-w) w) (hint w (2 * π)), r,
      add_zero]
  have h3 : ∫ a in (-(2 * π))..2 * π, F a = ∫ a in (0 : ℝ)..2 * π, g a := by
    have hint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hFc.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-(2 * π)) 0) (hint 0 (2 * π))]
    have hs : ∫ a in (-(2 * π))..0, F a = ∫ a in (0 : ℝ)..2 * π, F (a - 2 * π) := by
      rw [intervalIntegral.integral_comp_sub_right F (2 * π)]
      congr 1 <;> ring
    have hcomp : Continuous fun a => F (a - 2 * π) := hFc.comp (continuous_id.sub continuous_const)
    rw [hs, ← intervalIntegral.integral_add (hcomp.intervalIntegrable _ _)
      (hFc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [Set.uIcc_of_le (by linarith)] at ha
    simp only [hF]
    have hg' : g (a - 2 * π) = g a := by
      have := hper (a - 2 * π)
      rw [sub_add_cancel] at this
      exact this.symm
    have e : reg_cut (a / w) + reg_cut ((a - 2 * π) / w) = 1 := reg_cut_add_translate ha.1 ha.2
    rw [hg', ← add_mul, ← Complex.ofReal_add, add_comm, e]
    simp
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
  rw [h1, h2, h3, Complex.real_smul]
  push_cast
  field_simp

/-- An integral over `ℝ` of a function vanishing for `|x| ≥ 1` is the integral over `[-1, 1]`. -/
private lemma reg_integral_eq {g : ℝ → ℂ} (h0 : ∀ x, 1 ≤ |x| → g x = 0) :
    ∫ x, g x = ∫ x in (-1 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  apply h0
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- A function on the plane vanishing for `|P₁| ≥ 1` or `|P₂| ≥ 1`, continuous, is integrable. -/
private lemma reg_integrable_sq {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (h0 : ∀ P : ℝ × ℝ, (1 ≤ |P.1| ∨ 1 ≤ |P.2|) → F P = 0) : Integrable F := by
  refine hF.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    fun P hP => h0 P ?_)
  by_contra h
  push Not at h
  exact hP ⟨abs_lt.mp h.1 |>.1.le |> fun h1 => ⟨h1, (abs_lt.mp h.1).2.le⟩,
    (abs_lt.mp h.2).1.le, (abs_lt.mp h.2).2.le⟩

/-- A doubly periodic integral over one period in each variable as one chart integral over the
plane, with the product cutoff. -/
private lemma reg_unfold_two {G : ℝ → ℝ → ℂ} (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2)
    (h1 : ∀ a b, G (a + 2 * π) b = G a b) (h2 : ∀ a b, G a (b + 2 * π) = G a b) :
    ∫ a in (0 : ℝ)..2 * π, ∫ b in (0 : ℝ)..2 * π, G a b =
      ((3 * π / 2 : ℝ) : ℂ) ^ 2 * ∫ P : ℝ × ℝ,
        ((reg_cut P.1 * reg_cut P.2 : ℝ) : ℂ) * G (3 * π / 2 * P.1) (3 * π / 2 * P.2) := by
  have hπ := Real.pi_pos
  set w : ℝ := 3 * π / 2 with hw
  have hw0 : 0 < w := by positivity
  have hGa : ∀ a, Continuous (G a) := fun a => hG.comp (Continuous.prodMk_right a)
  have hrc : Continuous reg_cut := reg_cut_contDiff.continuous
  have hin : ∀ a, ∫ b in (0 : ℝ)..2 * π, G a b =
      (w : ℂ) * ∫ t in (-1 : ℝ)..1, (reg_cut t : ℂ) * G a (w * t) := fun a =>
    reg_unfold_one (hGa a) (h2 a)
  set K : ℝ → ℂ := fun a => ∫ t in (-1 : ℝ)..1, (reg_cut t : ℂ) * G a (w * t) with hK
  have hKc : Continuous K := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun a t => (reg_cut t : ℂ) * G a (w * t)) ?_ (-1) 1
    exact (Complex.continuous_ofReal.comp (hrc.comp continuous_snd)).mul
      (hG.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))
  have hKp : ∀ a, K (a + 2 * π) = K a := fun a => by simp only [hK, h1]
  have hout : ∫ a in (0 : ℝ)..2 * π, K a =
      (w : ℂ) * ∫ s in (-1 : ℝ)..1, (reg_cut s : ℂ) * K (w * s) :=
    reg_unfold_one hKc hKp
  have hFc : Continuous fun P : ℝ × ℝ =>
      ((reg_cut P.1 * reg_cut P.2 : ℝ) : ℂ) * G (w * P.1) (w * P.2) :=
    (Complex.continuous_ofReal.comp ((hrc.comp continuous_fst).mul (hrc.comp continuous_snd))).mul
      (hG.comp ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)))
  have hFi : Integrable fun P : ℝ × ℝ =>
      ((reg_cut P.1 * reg_cut P.2 : ℝ) : ℂ) * G (w * P.1) (w * P.2) := by
    refine reg_integrable_sq hFc fun P hP => ?_
    rcases hP with h | h
    · simp [reg_cut_eq_zero h]
    · simp [reg_cut_eq_zero h]
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ s : ℝ, ∫ t : ℝ, ((reg_cut s * reg_cut t : ℝ) : ℂ) * G (w * s) (w * t) =
      (reg_cut s : ℂ) * K (w * s) := by
    intro s
    simp only [hK]
    rw [reg_integral_eq (fun t ht => by simp [reg_cut_eq_zero ht]),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast
    ring
  simp only [hinner]
  rw [reg_integral_eq (fun s hs => by simp [reg_cut_eq_zero hs])]
  calc ∫ a in (0 : ℝ)..2 * π, ∫ b in (0 : ℝ)..2 * π, G a b
      = ∫ a in (0 : ℝ)..2 * π, (w : ℂ) * K a := intervalIntegral.integral_congr fun a _ => hin a
    _ = (w : ℂ) * ∫ a in (0 : ℝ)..2 * π, K a := intervalIntegral.integral_const_mul _ _
    _ = _ := by rw [hout]; ring

/-- The derivative of `(X, Z) ↦ g₁(X) + g₂(Z)` in the direction `w`. -/
private lemma reg_fderiv_sum {g₁ g₂ : ℝ → ℝ} (h₁ : Differentiable ℝ g₁)
    (h₂ : Differentiable ℝ g₂) (Q w : ℝ × ℝ) :
    fderiv ℝ (fun Q : ℝ × ℝ => g₁ Q.1 + g₂ Q.2) Q w = deriv g₁ Q.1 * w.1 + deriv g₂ Q.2 * w.2 := by
  have d₁ : HasFDerivAt (fun Q : ℝ × ℝ => g₁ Q.1)
      (deriv g₁ Q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) Q :=
    (h₁ Q.1).hasDerivAt.comp_hasFDerivAt Q (hasFDerivAt_fst)
  have d₂ : HasFDerivAt (fun Q : ℝ × ℝ => g₂ Q.2)
      (deriv g₂ Q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) Q :=
    (h₂ Q.2).hasDerivAt.comp_hasFDerivAt Q (hasFDerivAt_snd)
  have hd : HasFDerivAt (fun Q : ℝ × ℝ => g₁ Q.1 + g₂ Q.2)
      (deriv g₁ Q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv g₂ Q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) Q := d₁.add d₂
  rw [hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]

/-- The level curvature of `(X, Z) ↦ g₁(X) + g₂(Z)`: `g₁'' g₂'² + g₂'' g₁'²`. -/
private lemma reg_levelCurvature_sum {g₁ g₂ : ℝ → ℝ} (h₁ : Differentiable ℝ g₁)
    (h₂ : Differentiable ℝ g₂) (h₁' : Differentiable ℝ (deriv g₁))
    (h₂' : Differentiable ℝ (deriv g₂)) (P : ℝ × ℝ) :
    levelCurvature (fun Q : ℝ × ℝ => g₁ Q.1 + g₂ Q.2) P =
      deriv (deriv g₁) P.1 * deriv g₂ P.2 ^ 2 + deriv (deriv g₂) P.2 * deriv g₁ P.1 ^ 2 := by
  have e : ∀ v : ℝ × ℝ, (fun Q : ℝ × ℝ => fderiv ℝ (fun Q : ℝ × ℝ => g₁ Q.1 + g₂ Q.2) Q v) =
      fun Q => (fun x => deriv g₁ x * v.1) Q.1 + (fun y => deriv g₂ y * v.2) Q.2 := fun v => by
    funext Q; rw [reg_fderiv_sum h₁ h₂]
  have d2 : ∀ v w : ℝ × ℝ,
      fderiv ℝ (fun Q : ℝ × ℝ => fderiv ℝ (fun Q : ℝ × ℝ => g₁ Q.1 + g₂ Q.2) Q v) P w =
      deriv (deriv g₁) P.1 * v.1 * w.1 + deriv (deriv g₂) P.2 * v.2 * w.2 := fun v w => by
    rw [e v, reg_fderiv_sum (h₁'.mul_const v.1) (h₂'.mul_const v.2), deriv_mul_const_field,
      deriv_mul_const_field]
  unfold levelCurvature
  simp only [d2]
  simp only [reg_fderiv_sum h₁ h₂]
  ring

/-! ### The chart function and its derivative bounds -/

/-- The symbol in the chart coordinates `p = (3π/2) P`: `2 cos((3π/2) P₁) + 2 cos((3π/2) P₂)`. -/
def reg_F (P : ℝ × ℝ) : ℝ :=
  2 * Real.cos (3 * π / 2 * P.1) + 2 * Real.cos (3 * π / 2 * P.2)

/-- The product cutoff of the chart. -/
def reg_chi (P : ℝ × ℝ) : ℝ := reg_cut P.1 * reg_cut P.2

private lemma reg_F_contDiff : ContDiff ℝ ∞ reg_F := by
  unfold reg_F
  fun_prop

private lemma reg_chi_contDiff : ContDiff ℝ ∞ reg_chi :=
  (reg_cut_contDiff.comp contDiff_fst).mul (reg_cut_contDiff.comp contDiff_snd)

private lemma reg_chi_zero (P : ℝ × ℝ) (hP : P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1)) :
    reg_chi P = 0 := by
  rw [Set.mem_Icc, Prod.le_def, Prod.le_def] at hP
  simp only [not_and_or, not_le] at hP
  unfold reg_chi
  have : 1 ≤ |P.1| ∨ 1 ≤ |P.2| := by
    rcases hP with (h | h) | (h | h)
    · left; rw [abs_of_neg (by linarith)]; linarith
    · right; rw [abs_of_neg (by linarith)]; linarith
    · left; rw [abs_of_pos (by linarith)]; linarith
    · right; rw [abs_of_pos (by linarith)]; linarith
  rcases this with h | h
  · rw [reg_cut_eq_zero h, zero_mul]
  · rw [reg_cut_eq_zero h, mul_zero]

/-- The derivatives of order `≤ 8` of the chart function and cutoff are bounded on the square. -/
private lemma reg_deriv_bound : ∃ B : ℝ, ∀ k : ℕ, k ≤ 8 → ∀ P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1),
    ‖iteratedFDeriv ℝ k reg_F P‖ ≤ B ∧ ‖iteratedFDeriv ℝ k reg_chi P‖ ≤ B := by
  have hK : IsCompact (Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1)) := isCompact_Icc
  have hk : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1),
      ‖iteratedFDeriv ℝ k reg_F P‖ ≤ B ∧ ‖iteratedFDeriv ℝ k reg_chi P‖ ≤ B := by
    intro k
    obtain ⟨B₁, h₁⟩ := hK.exists_bound_of_continuousOn
      ((reg_F_contDiff.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn)
    obtain ⟨B₂, h₂⟩ := hK.exists_bound_of_continuousOn
      ((reg_chi_contDiff.continuous_iteratedFDeriv (m := k)
        (by exact_mod_cast le_top)).continuousOn)
    refine ⟨max (max B₁ B₂) 0, le_max_right _ _, fun P hP => ⟨?_, ?_⟩⟩
    · exact (h₁ P hP).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (h₂ P hP).trans ((le_max_right _ _).trans (le_max_left _ _))
  choose Bk hBk0 hBk using hk
  refine ⟨∑ k ∈ Finset.range 9, Bk k, fun k hk P hP => ?_⟩
  have : Bk k ≤ ∑ k ∈ Finset.range 9, Bk k :=
    Finset.single_le_sum (f := Bk) (fun i _ => hBk0 i) (Finset.mem_range.2 (by omega))
  exact ⟨(hBk k P hP).1.trans this, (hBk k P hP).2.trans this⟩

/-! ### The level curvature of the chart function -/

private lemma reg_deriv_cos (w : ℝ) : deriv (fun x : ℝ => 2 * Real.cos (w * x)) =
    fun x => -(2 * w) * Real.sin (w * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => w * x) w x := by simpa using (hasDerivAt_id x).const_mul w
  rw [((h.cos).const_mul 2).deriv]
  ring

private lemma reg_deriv_sin (w : ℝ) : deriv (fun x : ℝ => -(2 * w) * Real.sin (w * x)) =
    fun x => -(2 * w ^ 2) * Real.cos (w * x) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => w * x) w x := by simpa using (hasDerivAt_id x).const_mul w
  rw [((h.sin).const_mul (-(2 * w))).deriv]
  ring

/-- The level curvature of the chart function:
`−8 w⁴ (cos x + cos z)(1 − cos x cos z)`, `x = w P₁`, `z = w P₂`, `w = 3π/2`. -/
private lemma reg_F_levelCurvature (P : ℝ × ℝ) :
    levelCurvature reg_F P = -8 * (3 * π / 2) ^ 4 *
      (Real.cos (3 * π / 2 * P.1) + Real.cos (3 * π / 2 * P.2)) *
      (1 - Real.cos (3 * π / 2 * P.1) * Real.cos (3 * π / 2 * P.2)) := by
  set w : ℝ := 3 * π / 2 with hw
  have hd : Differentiable ℝ (fun x : ℝ => 2 * Real.cos (w * x)) := by fun_prop
  have hd' : Differentiable ℝ (fun x : ℝ => -(2 * w) * Real.sin (w * x)) := by fun_prop
  have h := reg_levelCurvature_sum hd hd (by rw [reg_deriv_cos]; exact hd')
    (by rw [reg_deriv_cos]; exact hd') P
  have e : reg_F = fun Q : ℝ × ℝ => (fun x : ℝ => 2 * Real.cos (w * x)) Q.1 +
      (fun x : ℝ => 2 * Real.cos (w * x)) Q.2 := rfl
  rw [e, h]
  simp only [reg_deriv_cos, reg_deriv_sin]
  have e1 := Real.sin_sq_add_cos_sq (w * P.1)
  have e2 := Real.sin_sq_add_cos_sq (w * P.2)
  linear_combination (-(8 * w ^ 4) * Real.cos (w * P.1)) * e2 +
    (-(8 * w ^ 4) * Real.cos (w * P.2)) * e1

/-- On the part of the chart within `min(e₀/8, κ/16)` of a level `λ` with `e₀/4 ≤ |λ| ≤ 4 − κ/4`
the level curvature of the chart function is at least `8 (3π/2)⁴ (e₀/16)(3κ/64)` in absolute
value. -/
private lemma reg_curvature_lower {κ e₀ lev : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4)
    (h1 : e₀ / 4 ≤ |lev|) (h2 : |lev| ≤ 4 - κ / 4) {P : ℝ × ℝ}
    (hP : |reg_F P - lev| ≤ min (e₀ / 8) (κ / 16)) :
    8 * (3 * π / 2) ^ 4 * (e₀ / 16) * (3 * κ / 64) ≤ |levelCurvature reg_F P| := by
  have hπ := Real.pi_pos
  set x : ℝ := Real.cos (3 * π / 2 * P.1) with hx
  set z : ℝ := Real.cos (3 * π / 2 * P.2) with hz
  have hF : reg_F P = 2 * (x + z) := by simp only [reg_F, hx, hz]; ring
  have hP1 : |reg_F P - lev| ≤ e₀ / 8 := hP.trans (min_le_left _ _)
  have hP2 : |reg_F P - lev| ≤ κ / 16 := hP.trans (min_le_right _ _)
  have hlow : e₀ / 8 ≤ |reg_F P| := by
    have := abs_sub_abs_le_abs_sub lev (reg_F P)
    rw [abs_sub_comm] at this
    linarith
  have hup : |reg_F P| ≤ 4 - 3 * κ / 16 := by
    have := abs_sub_abs_le_abs_sub (reg_F P) lev
    linarith
  have hs1 : e₀ / 16 ≤ |x + z| := by
    rw [hF, abs_mul, abs_two] at hlow; linarith
  have hs2 : |x + z| ≤ 2 - 3 * κ / 32 := by
    rw [hF, abs_mul, abs_two] at hup; linarith
  have hsq : (x + z) ^ 2 ≤ (2 - 3 * κ / 32) ^ 2 := by
    have : |x + z| ^ 2 ≤ (2 - 3 * κ / 32) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs2 2
    rwa [sq_abs] at this
  have hxz : x * z ≤ (x + z) ^ 2 / 4 := by nlinarith [sq_nonneg (x - z)]
  have hq : 3 * κ / 64 ≤ 1 - x * z := by nlinarith
  rw [reg_F_levelCurvature]
  have e : |-8 * (3 * π / 2) ^ 4 * (x + z) * (1 - x * z)| =
      8 * (3 * π / 2) ^ 4 * (|x + z| * (1 - x * z)) := by
    rw [show -8 * (3 * π / 2) ^ 4 * (x + z) * (1 - x * z) =
        -(8 * (3 * π / 2) ^ 4 * ((x + z) * (1 - x * z))) by ring, abs_neg,
      abs_mul (8 * (3 * π / 2) ^ 4) ((x + z) * (1 - x * z)),
      abs_of_pos (by positivity : (0 : ℝ) < 8 * (3 * π / 2) ^ 4),
      abs_mul (x + z) (1 - x * z), abs_of_pos (by linarith : 0 < 1 - x * z)]
  rw [e]
  have h3 : e₀ / 16 * (3 * κ / 64) ≤ |x + z| * (1 - x * z) := mul_le_mul hs1 hq (by positivity)
    (abs_nonneg _)
  have h4 : (0 : ℝ) < 8 * (3 * π / 2) ^ 4 := by positivity
  nlinarith

/-! ### The decay of the plane kernel on the regular part -/

/-- The plane kernel is `(w/(2π))² = 9/16` times the chart integral
`∫ e^{i w y·P} χ(P)/(f(P) − z) dP`, `w = 3π/2`. -/
private lemma reg_planeKernel_eq (z : ℂ) (hz : 0 < z.im) (y : ℤ × ℤ) :
    planeKernel z y = (((2 * π : ℂ) ^ 2)⁻¹ * ((3 * π / 2 : ℝ) : ℂ) ^ 2) *
      ∫ P : ℝ × ℝ,
        Complex.exp (Complex.I * ((3 * π / 2 * y.1 * P.1 + 3 * π / 2 * y.2 * P.2 : ℝ) : ℂ)) *
          (reg_chi P : ℂ) / ((reg_F P : ℂ) - (z.re : ℂ) - Complex.I / ((1 / z.im : ℝ) : ℂ)) := by
  set G : ℝ → ℝ → ℂ := fun a b => Complex.exp (Complex.I * ((a * y.1 + b * y.2 : ℝ) : ℂ)) *
    (((symbol (a, b) : ℝ) : ℂ) - z)⁻¹ with hG
  have hne : ∀ p : ℝ × ℝ, ((symbol p : ℝ) : ℂ) - z ≠ 0 := fun p h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    linarith
  have hGc : Continuous fun p : ℝ × ℝ => G p.1 p.2 := by
    simp only [hG]
    refine Continuous.mul (by fun_prop) (Continuous.inv₀ ?_ fun p => hne (p.1, p.2))
    unfold symbol
    fun_prop
  have hper : ∀ n : ℤ, Complex.exp (Complex.I * ((n * (2 * π) : ℝ) : ℂ)) = 1 := fun n => by
    have := Complex.exp_int_mul_two_pi_mul_I n
    rw [← this]
    congr 1
    push_cast
    ring
  have hG1 : ∀ a b, G (a + 2 * π) b = G a b := fun a b => by
    simp only [hG, symbol, Real.cos_add_two_pi]
    congr 1
    rw [show ((a + 2 * π) * (y.1 : ℝ) + b * y.2 : ℝ) = (a * y.1 + b * y.2) + y.1 * (2 * π) by ring,
      Complex.ofReal_add, mul_add, Complex.exp_add, hper, mul_one]
  have hG2 : ∀ a b, G a (b + 2 * π) = G a b := fun a b => by
    simp only [hG, symbol, Real.cos_add_two_pi]
    congr 1
    rw [show (a * y.1 + (b + 2 * π) * (y.2 : ℝ) : ℝ) = (a * y.1 + b * y.2) + y.2 * (2 * π) by ring,
      Complex.ofReal_add, mul_add, Complex.exp_add, hper, mul_one]
  have hu := reg_unfold_two hGc hG1 hG2
  have hz' : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  have hη : (z.im : ℝ) ≠ 0 := hz.ne'
  unfold planeKernel torusAvg
  change ((2 * π : ℂ) ^ 2)⁻¹ * ∫ a in (0 : ℝ)..2 * π, ∫ b in (0 : ℝ)..2 * π, G a b = _
  rw [hu, ← mul_assoc]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun P => ?_
  simp only [hG, reg_chi]
  have e1 : (((symbol (3 * π / 2 * P.1, 3 * π / 2 * P.2)) : ℝ) : ℂ) = (reg_F P : ℂ) := rfl
  rw [e1]
  have e2 : (reg_F P : ℂ) - z = (reg_F P : ℂ) - (z.re : ℂ) - Complex.I / ((1 / z.im : ℝ) : ℂ) := by
    have hη' : (z.im : ℂ) ≠ 0 := by exact_mod_cast hη
    have : Complex.I / ((1 / z.im : ℝ) : ℂ) = Complex.I * (z.im : ℂ) := by
      push_cast; field_simp
    rw [this]
    conv_lhs => rw [hz']
    ring
  rw [← e2]
  have e3 : (3 * π / 2 * P.1 * (y.1 : ℝ) + 3 * π / 2 * P.2 * y.2 : ℝ) =
      3 * π / 2 * y.1 * P.1 + 3 * π / 2 * y.2 * P.2 := by ring
  rw [e3, div_eq_mul_inv]
  ring

/-- The lattice sup-norm `max(|y₁|, |y₂|)` of a point of `ℤ²`. -/
def reg_norm (y : ℤ × ℤ) : ℕ := max y.1.natAbs y.2.natAbs

private lemma reg_norm_real (y : ℤ × ℤ) :
    (reg_norm y : ℝ) = max |(y.1 : ℝ)| |(y.2 : ℝ)| := by
  simp only [reg_norm, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]

/-- The decay (5.2) of the plane kernel on the regular part, from the chart bound
(12.5) [fr:chart], with a polynomial rate: for `z = α + iη`, `e₀/4 ≤ |α| ≤ 4 − κ/4` and
`0 < η ≤ 1`, `|F^∞(y)|⁴ ≤ C₂ (1 + |y|)⁻²(1 + η|y|)⁻⁸`, the fourth power of
`C (1 + |y|)^{−1/2}(1 + η|y|)^{−2}`. -/
private theorem reg_plane_decay (κ e₀ : ℝ) (hκ : 0 < κ ∧ κ < 4) (he₀ : 0 < e₀) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ z : ℂ, e₀ / 4 ≤ |z.re| → |z.re| ≤ 4 - κ / 4 → 0 < z.im → z.im ≤ 1 →
      ∀ y : ℤ × ℤ, ‖planeKernel z y‖ ^ 4 ≤
        C₂ / ((1 + (reg_norm y : ℝ)) ^ 2 * (1 + z.im * (reg_norm y : ℝ)) ^ 8) := by
  obtain ⟨hκ0, hκ4⟩ := hκ
  have hπ := Real.pi_pos
  obtain ⟨B, hB⟩ := reg_deriv_bound
  have hc : 0 < 8 * (3 * π / 2) ^ 4 * (e₀ / 16) * (3 * κ / 64) := by positivity
  have hδ : 0 < min (e₀ / 8) (κ / 16) := lt_min (by positivity) (by positivity)
  obtain ⟨C₁, hC₁, hch⟩ := chart_fourier_le B _ _ hc hδ
  refine ⟨((3 / 4) ^ 2 * C₁) ^ 4, by positivity, fun z h1 h2 hz hz1 y => ?_⟩
  set η : ℝ := z.im with hη
  set n : ℝ := (reg_norm y : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hR : 1 ≤ 1 / η := by rw [le_div_iff₀ hz]; linarith
  have h8 : (8 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hchart := hch reg_F reg_chi (reg_F_contDiff.of_le h8) (reg_chi_contDiff.of_le h8)
    reg_chi_zero hB z.re (1 / η) hR
    (fun P _ hP => reg_curvature_lower hκ0 hκ4 h1 h2 hP) (3 * π / 2 * y.1) (3 * π / 2 * y.2)
  set w : ℝ := 3 * π / 2 with hw
  have hw0 : 0 < w := by positivity
  have hw1 : 1 ≤ w := by rw [hw]; linarith [Real.pi_gt_three]
  have hconst : ((2 * π : ℂ) ^ 2)⁻¹ * ((w : ℝ) : ℂ) ^ 2 = ((9 / 16 : ℝ) : ℂ) := by
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ.ne'
    rw [hw]
    push_cast
    field_simp
    ring
  have hD : max |w * (y.1 : ℝ)| |w * (y.2 : ℝ)| = w * n := by
    rw [hn, reg_norm_real, abs_mul, abs_mul, abs_of_pos hw0, ← mul_max_of_nonneg _ _ hw0.le]
  rw [hD] at hchart
  have hnorm : ‖planeKernel z y‖ ≤ 9 / 16 * (C₁ * (1 + w * n) ^ (-(1 / 2 : ℝ)) *
      (1 + w * n / (1 / η)) ^ (-(2 : ℝ))) := by
    rw [reg_planeKernel_eq z hz y, hconst, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (by norm_num)]
    exact mul_le_mul_of_nonneg_left hchart (by norm_num)
  have hu : 0 < 1 + w * n := by positivity
  have hv : 0 < 1 + w * n / (1 / η) := by positivity
  have hv' : w * n / (1 / η) = w * n * η := by field_simp
  have ha : ((1 + w * n) ^ (-(1 / 2 : ℝ))) ^ 4 = ((1 + w * n) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le,
      show (-(1 / 2 : ℝ)) * ((4 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le,
      Real.rpow_natCast]
  have hb : ((1 + w * n / (1 / η)) ^ (-(2 : ℝ))) ^ 4 = ((1 + w * n / (1 / η)) ^ 8)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le,
      show (-(2 : ℝ)) * ((4 : ℕ) : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv.le,
      Real.rpow_natCast]
  have h4 : ‖planeKernel z y‖ ^ 4 ≤ (9 / 16 * C₁) ^ 4 * (((1 + w * n) ^ 2)⁻¹ *
      ((1 + w * n / (1 / η)) ^ 8)⁻¹) := by
    calc ‖planeKernel z y‖ ^ 4 ≤ (9 / 16 * (C₁ * (1 + w * n) ^ (-(1 / 2 : ℝ)) *
          (1 + w * n / (1 / η)) ^ (-(2 : ℝ)))) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 4
      _ = (9 / 16 * C₁) ^ 4 * (((1 + w * n) ^ (-(1 / 2 : ℝ))) ^ 4 *
          ((1 + w * n / (1 / η)) ^ (-(2 : ℝ))) ^ 4) := by ring
      _ = _ := by rw [ha, hb]
  have h5 : (1 + n) ^ 2 ≤ (1 + w * n) ^ 2 := pow_le_pow_left₀ (by positivity)
    (by nlinarith) 2
  have h6 : (1 + η * n) ^ 8 ≤ (1 + w * n / (1 / η)) ^ 8 := pow_le_pow_left₀ (by positivity)
    (by rw [hv']; nlinarith [mul_nonneg hn0 hz.le]) 8
  have hC : (9 / 16 * C₁) ^ 4 = ((3 / 4) ^ 2 * C₁) ^ 4 := by norm_num
  rw [← hC, div_eq_mul_inv]
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← mul_inv]
  exact inv_anti₀ (by positivity) (mul_le_mul h5 h6 (by positivity) (by positivity))

/-- The pencil of the free data is `A − z`. -/
private lemma reg_pencil (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) :
    Anderson2D.Flow.fieldPencil (Anderson2D.Flow.respHam (l := L) 0) E
      (Anderson2D.Grid.remVar (1 / 𝔪) 0) (fun _ => m) =
      hopping L - (freeZ 𝔪 E m) • (1 : Matrix (Site L) (Site L) ℂ) := by
  ext a b
  simp only [Anderson2D.Flow.fieldPencil, Anderson2D.Flow.respHam, freeZ,
    Anderson2D.Grid.remVar, Pi.zero_apply, Complex.ofReal_zero, diagonal_zero, add_zero, neg_zero,
    Real.exp_zero, mul_one]
  by_cases hab : a = b
  · subst hab
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq]
    ring
  · simp [Matrix.sub_apply, Matrix.smul_apply, hab]

/-- The free `G` of the data is `Y⁻¹ F`. -/
private lemma reg_G (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) (hz : (freeZ 𝔪 E m).im ≠ 0) :
    (clData (l := L) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).G =
      ((m.im⁻¹ : ℝ) : ℂ) • freeKernel L (freeZ 𝔪 E m) := by
  have h := hopping_sub_smul_mul_freeKernel (L := L) (freeZ 𝔪 E m) hz
  unfold clData
  simp only []
  rw [reg_pencil, Matrix.inv_eq_right_inv h]

/-- The summand of `J(0)` of the free data. -/
private lemma reg_J0_term (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (a : Site L) (hz : (freeZ 𝔪 E m).im ≠ 0) :
    ∑ b, (clData (l := L) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).mass b *
      (clData (l := L) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).rho a b ^ (2 * 0) *
      (clData (l := L) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).D a b ^ 2 =
    (∑ b, ‖freeKernel L (freeZ 𝔪 E m) a b‖ ^ 4) / m.im ^ 3 := by
  set d := clData (l := L) E (1 / 𝔪) m.im (0, 0) (fun _ => m) with hd
  have hG := reg_G L 𝔪 E m hz
  rw [← hd] at hG
  have hy : ∀ b, d.y b = 1 := fun b => by
    simp only [hd, clData, Anderson2D.Flow.RespData.y]
    rw [Complex.div_ofReal_im]
    exact div_self hY.ne'
  have hm : d.m = 1 / (1 / 𝔪 * m.im) := rfl
  have hβ : d.β = m.im ^ 2 * (1 / 𝔪) := by
    simp only [hd, clData, Anderson2D.Grid.remVar, neg_zero, Real.exp_zero, mul_one]
  have hmass : ∀ b, d.mass b = (1 / 𝔪) ^ 2 * m.im ^ 3 := fun b => by
    simp only [Anderson2D.Flow.RespData.mass, Anderson2D.Flow.RespData.h, hy, hm, hβ]
    field_simp
  have hC : ∀ a b, ‖d.C a b‖ = 1 / 𝔪 * m.im * ‖freeKernel L (freeZ 𝔪 E m) a b‖ := fun a b => by
    simp only [Anderson2D.Flow.RespData.C, Matrix.of_apply, hy, hG, Real.sqrt_one,
      Complex.ofReal_one, mul_one, Matrix.smul_apply, smul_eq_mul, hβ]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Anderson2D.Flow.RespData.D, hmass, hC, hm]
  have : (1 : ℝ) / 𝔪 ≠ 0 := by positivity
  field_simp
  ring

/-- `J(0)` of the free data is at most `Y⁻³` times a common bound of the row sums
`Σ_b |F_ab|⁴`, by (19.6) [ts:convert]. -/
private lemma reg_freeJ0_le (L : ℕ) [NeZero L] (𝔪 E : ℝ) (m : ℂ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (S : ℝ) (hS : ∀ a : Site L, ∑ b, ‖freeKernel L (freeZ 𝔪 E m) a b‖ ^ 4 ≤ S) :
    freeJ0 L 𝔪 E m ≤ S / m.im ^ 3 := by
  have hz : (freeZ 𝔪 E m).im ≠ 0 := by
    rw [Defs_freeZ_im]; exact (div_pos hY h𝔪).ne'
  unfold freeJ0 Anderson2D.Flow.RespData.J
  refine ciSup_le fun a => ?_
  rw [reg_J0_term L 𝔪 E m h𝔪 hY a hz]
  exact div_le_div_of_nonneg_right (hS a) (by positivity)

/-! ### The images of the plane kernel on the torus -/

/-- A shift of the representative `|y| ≤ L/2` by `Lk` has absolute value at least `L|k|/2`. -/
private lemma reg_shift_lower (L : ℕ) (y k : ℤ) (hy : 2 * |y| ≤ (L : ℤ)) :
    (L : ℤ) * |k| ≤ 2 * |y + L * k| := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have h1 : (L : ℤ) ≤ L * |k| :=
    le_mul_of_one_le_right (Int.natCast_nonneg L) (Int.one_le_abs hk)
  have h2 := abs_sub (y + (L : ℤ) * k) y
  rw [add_sub_cancel_left, abs_mul, Nat.abs_cast] at h2
  linarith

/-- The two-sided geometric series `Σ_{n ∈ ℤ} q^{|n|} = (1 + q)/(1 − q)`. -/
private lemma reg_hasSum_natAbs (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℤ => q ^ n.natAbs) ((1 + q) / (1 - q)) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have hpos : HasSum (fun n : ℕ => q ^ (n : ℤ).natAbs) (1 - q)⁻¹ := by simpa using hg
  have hneg : HasSum (fun n : ℕ => q ^ (-((n : ℤ) + 1)).natAbs) (q * (1 - q)⁻¹) := by
    have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
    simp only [e, pow_succ']
    exact hg.mul_left q
  have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => q ^ n.natAbs) hpos hneg
  have e : (1 + q) / (1 - q) = (1 - q)⁻¹ + q * (1 - q)⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  rw [e]
  exact h

/-- The images `y + Lk` with `k ≠ 0` of the nearest image `y` contribute at most
`8q/(η(1 − q)²)`, `q = e^{−ηL/32}`, to the sum of the plane kernels over all images. -/
private lemma reg_norm_le_images (L : ℕ) (z : ℂ) (hz : 0 < z.im) (hz1 : z.im ≤ 1)
    (hL : 0 < L) (y : ℤ × ℤ) (hy1 : 2 * |y.1| ≤ (L : ℤ)) (hy2 : 2 * |y.2| ≤ (L : ℤ)) (a : ℂ)
    (ha : HasSum (fun k : ℤ × ℤ => planeKernel z (y.1 + L * k.1, y.2 + L * k.2)) a) :
    ‖a‖ ≤ ‖planeKernel z y‖ + 8 * Real.exp (-(z.im * L / 32)) /
      (z.im * (1 - Real.exp (-(z.im * L / 32))) ^ 2) := by
  set q : ℝ := Real.exp (-(z.im * L / 32)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    have : (0 : ℝ) < L := by exact_mod_cast hL
    have := mul_pos hz this
    linarith
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hS := reg_hasSum_natAbs q hq0.le hq1
  have hg := hS.mul hS (hS.summable.mul_of_nonneg hS.summable
    (fun _ => pow_nonneg hq0.le _) (fun _ => pow_nonneg hq0.le _))
  have hb := ((hg.sub (hasSum_ite_eq (0 : ℤ × ℤ) (1 : ℝ))).mul_left (2 / z.im)).add
    (hasSum_ite_eq (0 : ℤ × ℤ) ‖planeKernel z y‖)
  refine (ha.norm_le_of_bounded hb fun k => ?_).trans_eq ?_
  · by_cases hk : k = 0
    · subst hk
      simp
    simp only [ite_eq_right hk, sub_zero, add_zero]
    refine (planeKernel_norm_le_exp z hz hz1 _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hpow : ∀ n : ℤ, q ^ n.natAbs = Real.exp (-(z.im * L / 32) * ((|n| : ℤ) : ℝ)) :=
      fun n => by rw [hq, ← Real.exp_natCast_mul, mul_comm, Nat.cast_natAbs]
    rw [hpow, hpow, ← Real.exp_add, Real.exp_le_exp]
    have h1 : (L : ℝ) * ((|k.1| : ℤ) : ℝ) ≤ 2 * ((|y.1 + L * k.1| : ℤ) : ℝ) := by
      exact_mod_cast reg_shift_lower L y.1 k.1 hy1
    have h2 : (L : ℝ) * ((|k.2| : ℤ) : ℝ) ≤ 2 * ((|y.2 + L * k.2| : ℤ) : ℝ) := by
      exact_mod_cast reg_shift_lower L y.2 k.2 hy2
    rw [Int.cast_add]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hz.le]
  · field_simp
    ring

/-- The centred representative of a site of the torus: each coordinate is the integer of
absolute value at most `L/2` in its residue class. -/
def reg_rep (L : ℕ) [NeZero L] (d : Site L) : ℤ × ℤ := (d.1.valMinAbs, d.2.valMinAbs)

private lemma reg_rep_bound {L : ℕ} [NeZero L] (d : Site L) :
    2 * |(reg_rep L d).1| ≤ (L : ℤ) ∧ 2 * |(reg_rep L d).2| ≤ (L : ℤ) := by
  have h : ∀ t : ZMod L, 2 * |t.valMinAbs| ≤ (L : ℤ) := fun t => by
    have := ZMod.natAbs_valMinAbs_le t
    rw [Int.abs_eq_natAbs]
    omega
  exact ⟨h _, h _⟩

private lemma reg_rep_injective {L : ℕ} [NeZero L] : Function.Injective (reg_rep L) := by
  intro d d' h
  simp only [reg_rep, Prod.mk.injEq] at h
  refine Prod.ext ?_ ?_
  · rw [← ZMod.coe_valMinAbs d.1, h.1, ZMod.coe_valMinAbs]
  · rw [← ZMod.coe_valMinAbs d.2, h.2, ZMod.coe_valMinAbs]

private lemma reg_val_eq {L : ℕ} [NeZero L] (t : ZMod L) :
    ∃ s : ℤ, (t.val : ℤ) = t.valMinAbs + L * s := by
  have h : ((t.val : ℤ) : ZMod L) = ((t.valMinAbs : ℤ) : ZMod L) := by
    rw [ZMod.coe_valMinAbs]; simp
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  exact ⟨-s, by linarith⟩

/-- The kernel of the torus at a pair of sites is at most the plane kernel at the centred
representative plus the contribution of the other images. -/
private lemma reg_site_le (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im) (hz1 : z.im ≤ 1)
    (a b : Site L) :
    ‖freeKernel L z a b‖ ≤ ‖planeKernel z (reg_rep L (a - b))‖ +
      8 * Real.exp (-(z.im * L / 32)) / (z.im * (1 - Real.exp (-(z.im * L / 32))) ^ 2) := by
  obtain ⟨s₁, hs₁⟩ := reg_val_eq (a - b).1
  obtain ⟨s₂, hs₂⟩ := reg_val_eq (a - b).2
  have hsum := freeKernel_hasSum_planeKernel L z hz a b
  have hsum' : HasSum (fun k : ℤ × ℤ => planeKernel z ((reg_rep L (a - b)).1 + L * k.1,
      (reg_rep L (a - b)).2 + L * k.2)) (freeKernel L z a b) := by
    refine ((Equiv.addRight (s₁, s₂)).hasSum_iff).mp ?_
    convert hsum using 2 with k
    simp only [Function.comp, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, reg_rep]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only []; rw [hs₁]; ring
    · simp only []; rw [hs₂]; ring
  exact reg_norm_le_images L z hz hz1 (Nat.pos_of_ne_zero (NeZero.ne L)) _
    (reg_rep_bound _).1 (reg_rep_bound _).2 _ hsum'

/-! ### Counting lattice points by their sup norm -/

/-- The box of the lattice points `|y₁|, |y₂| ≤ N`. -/
def reg_box (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

private lemma reg_norm_le_of_mem {N : ℕ} {y : ℤ × ℤ} (hy : y ∈ reg_box N) : reg_norm y ≤ N := by
  simp only [reg_box, Finset.mem_product, Finset.mem_Icc] at hy
  unfold reg_norm
  omega

/-- At most `8(n + 1)` points of the box have sup norm exactly `n`. -/
private lemma reg_shell_card (N n : ℕ) :
    ((reg_box N).filter (fun y => reg_norm y = n)).card ≤ 8 * (n + 1) := by
  have hI : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]; omega
  have hsub : (reg_box N).filter (fun y => reg_norm y = n) ⊆
      (({(n : ℤ)} ×ˢ Finset.Icc (-(n : ℤ)) n ∪ {-(n : ℤ)} ×ˢ Finset.Icc (-(n : ℤ)) n) ∪
        Finset.Icc (-(n : ℤ)) n ×ˢ {(n : ℤ)}) ∪ Finset.Icc (-(n : ℤ)) n ×ˢ {-(n : ℤ)} := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [reg_box, Finset.mem_product, Finset.mem_Icc] at hy1
    simp only [reg_norm] at hy2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
    omega
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le ({(n : ℤ)} ×ˢ Finset.Icc (-(n : ℤ)) n ∪
    {-(n : ℤ)} ×ˢ Finset.Icc (-(n : ℤ)) n ∪ Finset.Icc (-(n : ℤ)) n ×ˢ {(n : ℤ)})
    (Finset.Icc (-(n : ℤ)) n ×ˢ {-(n : ℤ)})
  have h2 := Finset.card_union_le ({(n : ℤ)} ×ˢ Finset.Icc (-(n : ℤ)) n ∪
    {-(n : ℤ)} ×ˢ Finset.Icc (-(n : ℤ)) n) (Finset.Icc (-(n : ℤ)) n ×ˢ {(n : ℤ)})
  have h3 := Finset.card_union_le ({(n : ℤ)} ×ˢ Finset.Icc (-(n : ℤ)) n)
    ({-(n : ℤ)} ×ˢ Finset.Icc (-(n : ℤ)) n)
  simp only [Finset.card_product, Finset.card_singleton, hI] at h1 h2 h3 ⊢
  omega

/-- A sum over the box by sup norm: `Σ_{|y| ≤ N} φ(|y|) ≤ Σ_{n ≤ N} 8(n + 1) φ(n)`. -/
private lemma reg_box_sum_le (φ : ℕ → ℝ) (hφ : ∀ n, 0 ≤ φ n) (N : ℕ) :
    ∑ y ∈ reg_box N, φ (reg_norm y) ≤ ∑ n ∈ Finset.range (N + 1), 8 * ((n : ℝ) + 1) * φ n := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := reg_norm) (t := Finset.range (N + 1))
    (fun y hy => Finset.mem_range.2 (Nat.lt_succ_of_le (reg_norm_le_of_mem hy)))]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.1 hy).2] :
    ∀ y ∈ (reg_box N).filter (fun y => reg_norm y = n), φ (reg_norm y) = φ n),
    Finset.sum_const, nsmul_eq_mul]
  have := reg_shell_card N n
  have h : (((reg_box N).filter (fun y => reg_norm y = n)).card : ℝ) ≤ 8 * ((n : ℝ) + 1) := by
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right h (hφ n)

/-- The row sum over the torus is at most the sum over the box `|y| ≤ L/2`, since the centred
representative is injective. -/
private lemma reg_sum_le_box (L : ℕ) [NeZero L] (a : Site L) (φ : ℕ → ℝ) (hφ : ∀ n, 0 ≤ φ n) :
    ∑ b : Site L, φ (reg_norm (reg_rep L (a - b))) ≤ ∑ y ∈ reg_box (L / 2), φ (reg_norm y) := by
  have hinj : Function.Injective (fun b : Site L => reg_rep L (a - b)) :=
    reg_rep_injective.comp (sub_right_injective)
  rw [← Finset.sum_image (f := fun y => φ (reg_norm y)) (g := fun b : Site L => reg_rep L (a - b))
    (fun x _ y _ h => hinj h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hφ _
  intro y hy
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
  have h1 := ZMod.natAbs_valMinAbs_le (a - b).1
  have h2 := ZMod.natAbs_valMinAbs_le (a - b).2
  simp only [reg_box, reg_rep, Finset.mem_product, Finset.mem_Icc]
  omega

/-! ### The logarithmic sum -/

/-- The harmonic sum `Σ_{n=0}^{M} 1/(n + 1) ≤ 1 + log(M + 1)`. -/
private lemma reg_harmonic (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), 1 / ((n : ℝ) + 1) ≤ 1 + Real.log ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hlog : 1 / (((M + 1 : ℕ) : ℝ) + 1) ≤ Real.log (((M + 1 : ℕ) : ℝ) + 1) -
        Real.log ((M : ℝ) + 1) := by
      push_cast
      have h := Real.log_le_sub_one_of_pos (x := ((M : ℝ) + 1) / ((M : ℝ) + 1 + 1))
        (by positivity)
      rw [Real.log_div hM.ne' (by positivity)] at h
      have e : ((M : ℝ) + 1) / ((M : ℝ) + 1 + 1) - 1 = -(1 / ((M : ℝ) + 1 + 1)) := by
        field_simp; ring
      rw [e] at h
      linarith
    linarith

/-- The tail `Σ_{n=M+1}^{N} n⁻² ≤ 1/M − 1/N`. -/
private lemma reg_inv_sq_tail (M : ℕ) (hM : 1 ≤ M) :
    ∀ N : ℕ, M ≤ N → ∑ n ∈ Finset.Ico (M + 1) (N + 1), ((n : ℝ) ^ 2)⁻¹ ≤ 1 / (M : ℝ) - 1 / N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top (by omega), Nat.cast_succ]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hM.trans hN
    have h : (((N : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- For `0 < η ≤ 1`: `Σ_{n=0}^{N} (1 + n)⁻¹(1 + ηn)⁻⁸ ≤ 4 + log(1/η)`. -/
private lemma reg_sum_bound (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), 1 / ((1 + (n : ℝ)) * (1 + η * n) ^ 8) ≤
      4 + Real.log (1 / η) := by
  have hrw : ∀ n : ℕ, 1 / ((1 + (n : ℝ)) * (1 + η * n) ^ 8) =
      (1 + (n : ℝ))⁻¹ * ((1 + η * n) ^ 8)⁻¹ := fun n => by
    rw [one_div, mul_inv]
  simp only [hrw]
  set M : ℕ := ⌈1 / η⌉₊ with hMdef
  have hη' : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (by
    have := Nat.ceil_pos.2 (by linarith : (0 : ℝ) < 1 / η); omega)
  have hMη : 1 / η ≤ M := Nat.le_ceil _
  have hMlt : (M : ℝ) < 1 / η + 1 := Nat.ceil_lt_add_one (by linarith)
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set g : ℕ → ℝ := fun n => (1 + (n : ℝ))⁻¹ * ((1 + η * n) ^ 8)⁻¹ with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by positivity
  -- the head
  have hA : ∑ n ∈ Finset.range (M + 1), g n ≤ 2 + Real.log (1 / η) + 1 := by
    have h1 : ∑ n ∈ Finset.range (M + 1), g n ≤ ∑ n ∈ Finset.range (M + 1), 1 / ((n : ℝ) + 1) := by
      refine Finset.sum_le_sum fun n _ => ?_
      simp only [hg]
      have : ((1 + η * n) ^ 8)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [mul_nonneg hη.le (Nat.cast_nonneg n)]))
      calc (1 + (n : ℝ))⁻¹ * ((1 + η * n) ^ 8)⁻¹ ≤ (1 + (n : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / ((n : ℝ) + 1) := by rw [mul_one, one_div, add_comm]
    have h2 := reg_harmonic M
    have h3 : Real.log ((M : ℝ) + 1) ≤ 2 + Real.log (1 / η) := by
      have h4 : (M : ℝ) + 1 ≤ 3 * (1 / η) := by linarith
      calc Real.log ((M : ℝ) + 1) ≤ Real.log (3 * (1 / η)) :=
            Real.log_le_log (by positivity) h4
        _ = Real.log 3 + Real.log (1 / η) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 + Real.log (1 / η) := by
            have := Real.log_le_sub_one_of_pos (x := 3) (by norm_num)
            linarith
    linarith
  -- the tail
  have hB : ∀ N : ℕ, M ≤ N → ∑ n ∈ Finset.Ico (M + 1) (N + 1), g n ≤ 1 := by
    intro N hN
    have hMη2 : 1 ≤ (M : ℝ) * η := by
      have := mul_le_mul_of_nonneg_right hMη hη.le
      rwa [one_div, inv_mul_cancel₀ hη.ne'] at this
    have h1 : ∀ n ∈ Finset.Ico (M + 1) (N + 1), g n ≤ ((M : ℝ) * η ^ 2)⁻¹ * ((n : ℝ) ^ 2)⁻¹ := by
      intro n hn
      have hn1 : M + 1 ≤ n := (Finset.mem_Ico.1 hn).1
      have hnM : (M : ℝ) ≤ n := by exact_mod_cast (by omega : M ≤ n)
      have hn0 : (0 : ℝ) < n := by linarith
      simp only [hg]
      have e1 : (1 + (n : ℝ))⁻¹ ≤ (M : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith
      have e2 : ((1 + η * n) ^ 8)⁻¹ ≤ (η ^ 2)⁻¹ * ((n : ℝ) ^ 2)⁻¹ := by
        rw [← mul_inv, ← mul_pow, inv_le_inv₀ (by positivity) (by positivity)]
        calc (η * n) ^ 2 ≤ (1 + η * n) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ ≤ (1 + η * n) ^ 8 := pow_le_pow_right₀ (by nlinarith [mul_pos hη hn0]) (by norm_num)
      calc (1 + (n : ℝ))⁻¹ * ((1 + η * n) ^ 8)⁻¹ ≤ (M : ℝ)⁻¹ * ((η ^ 2)⁻¹ * ((n : ℝ) ^ 2)⁻¹) :=
            mul_le_mul e1 e2 (by positivity) (by positivity)
        _ = ((M : ℝ) * η ^ 2)⁻¹ * ((n : ℝ) ^ 2)⁻¹ := by rw [mul_inv, mul_assoc]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 := reg_inv_sq_tail M hM1 N hN
    have hN0 : (0 : ℝ) < N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hM1.trans hN
      linarith
    have h3 : ∑ n ∈ Finset.Ico (M + 1) (N + 1), ((n : ℝ) ^ 2)⁻¹ ≤ 1 / (M : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    calc ((M : ℝ) * η ^ 2)⁻¹ * ∑ n ∈ Finset.Ico (M + 1) (N + 1), ((n : ℝ) ^ 2)⁻¹
        ≤ ((M : ℝ) * η ^ 2)⁻¹ * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (((M : ℝ) * η) ^ 2)⁻¹ := by field_simp
      _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hMη2)
  by_cases hNM : N ≤ M
  · refine le_trans ?_ (by linarith : 2 + Real.log (1 / η) + 1 ≤ 4 + Real.log (1 / η))
    refine le_trans ?_ hA
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      (fun n _ _ => hg0 n)
  · push Not at hNM
    rw [← Finset.sum_range_add_sum_Ico g (by omega : M + 1 ≤ N + 1)]
    have := hB N hNM.le
    linarith

/-! ### The other images are negligible -/

/-- On an even torus of side `L ≥ 𝔪⁴` with `η ≥ c/𝔪`, the contribution `T` of the images other
than the nearest satisfies `L² T⁴ ≤ 1` for `𝔪` large. -/
private lemma reg_image_tail (c : ℝ) (hc : 0 < c) : ∃ 𝔪₁ : ℝ, 1 ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (L : ℕ) (η : ℝ), 0 < η → η ≤ 1 → c / 𝔪 ≤ η → 𝔪 ^ 4 ≤ (L : ℝ) →
      (L : ℝ) ^ 2 * (8 * Real.exp (-(η * L / 32)) /
        (η * (1 - Real.exp (-(η * L / 32))) ^ 2)) ^ 4 ≤ 1 := by
  set K : ℝ := 32 ^ 4 * 120 * 8 ^ 5 / c ^ 8 with hK
  refine ⟨max 1 (max 32 K / c), le_max_left _ _, fun 𝔪 h𝔪 L η hη hη1 hcη hL => ?_⟩
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪2 : max 32 K / c ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  set t : ℝ := η * L with ht
  have ht1 : c * 𝔪 ^ 3 ≤ t := by
    have : c / 𝔪 * 𝔪 ^ 4 ≤ η * L := mul_le_mul hcη hL (by positivity) hη.le
    calc c * 𝔪 ^ 3 = c / 𝔪 * 𝔪 ^ 4 := by field_simp
      _ ≤ t := this
  have ht2 : max 32 K ≤ t := by
    have h3 : c * 𝔪 ≤ c * 𝔪 ^ 3 :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 𝔪 - 1) h𝔪0.le])
        hc.le
    have h' : max 32 K ≤ c * 𝔪 := by rwa [div_le_iff₀ hc, mul_comm] at h𝔪2
    linarith
  have ht32 : 32 ≤ t := (le_max_left _ _).trans ht2
  have htK : K ≤ t := (le_max_right _ _).trans ht2
  have ht0 : 0 < t := by linarith
  set q : ℝ := Real.exp (-(t / 32)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq2 : q ≤ 1 / 2 := by
    have h1 : q ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg] at h1
    calc q ≤ (Real.exp 1)⁻¹ := h1
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have h1q : 0 < 1 - q := by linarith
  have hT : 8 * q / (η * (1 - q) ^ 2) ≤ 32 * q / η := by
    have hsq : 1 ≤ 4 * (1 - q) ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) hη]
    nlinarith [mul_le_mul_of_nonneg_left hsq (mul_pos hq0 hη).le]
  have hT0 : 0 ≤ 8 * q / (η * (1 - q) ^ 2) := by positivity
  have hLt : (L : ℝ) = t * η⁻¹ := by rw [ht]; field_simp
  have hq4 : q ^ 4 = Real.exp (-(t / 8)) := by
    rw [hq, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hexp : Real.exp (-(t / 8)) ≤ 120 * 8 ^ 5 / t ^ 5 := by
    have h := Real.pow_div_factorial_le_exp (t / 8) (by positivity) 5
    have h5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [h5] at h
    rw [Real.exp_neg]
    have hp : 0 < (t / 8) ^ 5 / 120 := by positivity
    calc (Real.exp (t / 8))⁻¹ ≤ ((t / 8) ^ 5 / 120)⁻¹ := inv_anti₀ hp h
      _ = 120 * 8 ^ 5 / t ^ 5 := by field_simp
  have hinv : η⁻¹ ≤ 𝔪 / c := by
    rw [inv_eq_one_div, div_le_div_iff₀ hη hc]
    rw [div_le_iff₀ h𝔪0] at hcη
    nlinarith
  have hη6 : (η⁻¹) ^ 6 ≤ t ^ 2 / c ^ 8 := by
    have h1 : (η⁻¹) ^ 6 ≤ (𝔪 / c) ^ 6 := pow_le_pow_left₀ (by positivity) hinv 6
    have h2 : (𝔪 / c) ^ 6 = (𝔪 ^ 3) ^ 2 / c ^ 6 := by ring
    have h3 : 𝔪 ^ 3 ≤ t / c := by rw [le_div_iff₀ hc]; linarith
    calc (η⁻¹) ^ 6 ≤ (𝔪 / c) ^ 6 := h1
      _ = (𝔪 ^ 3) ^ 2 / c ^ 6 := h2
      _ ≤ (t / c) ^ 2 / c ^ 6 := by gcongr
      _ = t ^ 2 / c ^ 8 := by field_simp
  have hfin : (L : ℝ) ^ 2 * (8 * q / (η * (1 - q) ^ 2)) ^ 4 ≤ K / t := by
    calc (L : ℝ) ^ 2 * (8 * q / (η * (1 - q) ^ 2)) ^ 4
        ≤ (t * η⁻¹) ^ 2 * (32 * q / η) ^ 4 := by
          rw [hLt]; gcongr
      _ = 32 ^ 4 * t ^ 2 * q ^ 4 * (η⁻¹) ^ 6 := by rw [div_eq_mul_inv]; ring
      _ ≤ 32 ^ 4 * t ^ 2 * (120 * 8 ^ 5 / t ^ 5) * (t ^ 2 / c ^ 8) := by
          rw [hq4]; gcongr
      _ = K / t := by rw [hK]; field_simp
  calc (L : ℝ) ^ 2 * (8 * Real.exp (-(η * L / 32)) / (η * (1 - Real.exp (-(η * L / 32))) ^ 2)) ^ 4
      = (L : ℝ) ^ 2 * (8 * q / (η * (1 - q) ^ 2)) ^ 4 := rfl
    _ ≤ K / t := hfin
    _ ≤ 1 := by rw [div_le_one ht0]; exact htK

/-! ### The row sums of the fourth power -/

private lemma reg_pow4_add (u v : ℝ) : (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
  nlinarith [sq_nonneg (u - v), sq_nonneg (u + v), sq_nonneg (u ^ 2 - v ^ 2),
    sq_nonneg (u ^ 2 + v ^ 2), sq_nonneg (u * v), sq_nonneg (u ^ 2 - u * v),
    sq_nonneg (v ^ 2 - u * v)]

/-- The row sum `Σ_b |F_ab|⁴` of the free kernel is at most `64 C₂ (4 + log(1/η)) + 8`, given the
decay of the plane kernel and the smallness of the other images (the sum of (19.6)
[ts:convert]). -/
private lemma reg_row_bound (L : ℕ) [NeZero L] (z : ℂ) (hz : 0 < z.im) (hz1 : z.im ≤ 1)
    (C₂ : ℝ) (hC₂ : 0 < C₂)
    (hdec : ∀ y : ℤ × ℤ, ‖planeKernel z y‖ ^ 4 ≤
      C₂ / ((1 + (reg_norm y : ℝ)) ^ 2 * (1 + z.im * (reg_norm y : ℝ)) ^ 8))
    (htail : (L : ℝ) ^ 2 * (8 * Real.exp (-(z.im * L / 32)) /
      (z.im * (1 - Real.exp (-(z.im * L / 32))) ^ 2)) ^ 4 ≤ 1) (a : Site L) :
    ∑ b : Site L, ‖freeKernel L z a b‖ ^ 4 ≤ 64 * C₂ * (4 + Real.log (1 / z.im)) + 8 := by
  set T : ℝ := 8 * Real.exp (-(z.im * L / 32)) /
    (z.im * (1 - Real.exp (-(z.im * L / 32))) ^ 2) with hT
  have hT0 : 0 ≤ T := by
    have hq1 : Real.exp (-(z.im * L / 32)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
      have := mul_pos hz this
      linarith
    have : 0 < 1 - Real.exp (-(z.im * L / 32)) := by linarith
    simp only [hT]
    positivity
  set φ : ℕ → ℝ := fun n => C₂ / ((1 + (n : ℝ)) ^ 2 * (1 + z.im * (n : ℝ)) ^ 8) with hφ
  have hφ0 : ∀ n, 0 ≤ φ n := fun n => by simp only [hφ]; positivity
  have h1 : ∀ b : Site L, ‖freeKernel L z a b‖ ^ 4 ≤
      8 * (φ (reg_norm (reg_rep L (a - b))) + T ^ 4) := fun b => by
    have h := reg_site_le L z hz hz1 a b
    calc ‖freeKernel L z a b‖ ^ 4 ≤ (‖planeKernel z (reg_rep L (a - b))‖ + T) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) h 4
      _ ≤ 8 * (‖planeKernel z (reg_rep L (a - b))‖ ^ 4 + T ^ 4) := reg_pow4_add _ _
      _ ≤ 8 * (φ (reg_norm (reg_rep L (a - b))) + T ^ 4) := by
          gcongr
          exact hdec _
  have h2 : ∑ b : Site L, ‖freeKernel L z a b‖ ^ 4 ≤
      8 * (∑ b : Site L, φ (reg_norm (reg_rep L (a - b)))) + 8 * ((L : ℝ) ^ 2 * T ^ 4) := by
    refine (Finset.sum_le_sum fun b _ => h1 b).trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have h3 : ∑ b : Site L, φ (reg_norm (reg_rep L (a - b))) ≤
      8 * C₂ * (4 + Real.log (1 / z.im)) := by
    refine (reg_sum_le_box L a φ hφ0).trans ((reg_box_sum_le φ hφ0 (L / 2)).trans ?_)
    have h4 : ∀ n : ℕ, 8 * ((n : ℝ) + 1) * φ n =
        8 * C₂ * (1 / ((1 + (n : ℝ)) * (1 + z.im * n) ^ 8)) := fun n => by
      simp only [hφ]
      field_simp
      ring
    simp only [h4]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (reg_sum_bound z.im hz hz1 (L / 2)) (by positivity)
  nlinarith

/-! ### The theorem -/

/-- (19.7) [ts:reg-fourth]: on the regular part `J(0) ≤ C(1 + log 𝔪)`. -/
theorem reg_fourth (κ e₀ : ℝ) (hκ : 0 < κ ∧ κ < 4) (he₀ : 0 < e₀) :
    ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 4 ≤ (L : ℝ) →
    ∀ E : ℝ, e₀ / 2 ≤ |E| → |E| ≤ 4 - κ / 2 →
      ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → freeJ0 L 𝔪 E m ≤ C * (1 + Real.log 𝔪) := by
  obtain ⟨hκ0, hκ4⟩ := hκ
  obtain ⟨c, C_r, 𝔪_r, hc, hCr, hroot⟩ := reg_root κ e₀ ⟨hκ0, hκ4⟩ he₀
  obtain ⟨C₂, hC₂, hdec⟩ := reg_plane_decay κ e₀ ⟨hκ0, hκ4⟩ he₀
  obtain ⟨𝔪₁, h𝔪₁, htail⟩ := reg_image_tail c hc
  set H : ℝ := 1 + max 0 (Real.log (2 / e₀)) with hH
  have hH1 : 1 ≤ H := by rw [hH]; linarith [le_max_left 0 (Real.log (2 / e₀))]
  refine ⟨c⁻¹ ^ 3 * (64 * C₂ * (4 + |Real.log c|) + 8 + 64 * C₂),
    max (max 𝔪_r 𝔪₁) (max (C_r * H) (max (4 * C_r / e₀) (4 * C_r / κ))), by positivity, ?_⟩
  intro 𝔪 h𝔪 L _ hLe hL E hE1 hE2 m hm
  have h𝔪r : 𝔪_r ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_trans h𝔪₁ (le_max_right _ _)) (le_trans (le_max_left _ _) h𝔪)
  have h𝔪H : C_r * H ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪e : 4 * C_r / e₀ ≤ 𝔪 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) h𝔪
  have h𝔪κ : 4 * C_r / κ ≤ 𝔪 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) h𝔪
  have hm0 : 0 < 𝔪 := by linarith
  obtain ⟨-, hcY, hYC, -, hαE, -, -⟩ := (hroot 𝔪 h𝔪r L hLe hL E hE1 hE2).2 m hm
  have hh1 := Defs_one_le_heightFn 𝔪 E
  have hhH : heightFn 𝔪 E ≤ H := by
    unfold heightFn
    rw [hH]
    have hE0 : 0 < |E| := lt_of_lt_of_le (by positivity) hE1
    have hpos : 0 < 1 / 𝔪 := by positivity
    have h1 : 1 / (|E| + 1 / 𝔪) ≤ 2 / e₀ := by
      calc 1 / (|E| + 1 / 𝔪) ≤ 1 / (e₀ / 2) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = 2 / e₀ := by field_simp
    have h2 : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log (2 / e₀) :=
      Real.log_le_log (by positivity) h1
    linarith [max_le_max (le_refl (0 : ℝ)) h2]
  have hY : c ≤ m.im := by nlinarith
  have hY0 : 0 < m.im := lt_of_lt_of_le hc hY
  have hYle : m.im ≤ C_r * H := by nlinarith
  have hzim : (freeZ 𝔪 E m).im = m.im / 𝔪 := Defs_freeZ_im 𝔪 E m
  have hz0 : 0 < (freeZ 𝔪 E m).im := by rw [hzim]; positivity
  have hz1 : (freeZ 𝔪 E m).im ≤ 1 := by
    rw [hzim, div_le_one hm0]; linarith
  have hcη : c / 𝔪 ≤ (freeZ 𝔪 E m).im := by
    rw [hzim]; exact div_le_div_of_nonneg_right hY hm0.le
  have hCr𝔪 : C_r / 𝔪 ≤ e₀ / 4 := by
    rw [div_le_iff₀ hm0]
    rw [div_le_iff₀ he₀] at h𝔪e
    linarith
  have hCr𝔪' : C_r / 𝔪 ≤ κ / 4 := by
    rw [div_le_iff₀ hm0]
    rw [div_le_iff₀ hκ0] at h𝔪κ
    linarith
  have hα1 : e₀ / 4 ≤ |(freeZ 𝔪 E m).re| := by
    have := abs_sub_abs_le_abs_sub E (freeZ 𝔪 E m).re
    rw [abs_sub_comm] at this
    linarith
  have hα2 : |(freeZ 𝔪 E m).re| ≤ 4 - κ / 4 := by
    have := abs_sub_abs_le_abs_sub (freeZ 𝔪 E m).re E
    linarith
  have hS : ∀ a : Site L, ∑ b, ‖freeKernel L (freeZ 𝔪 E m) a b‖ ^ 4 ≤
      64 * C₂ * (4 + Real.log (1 / (freeZ 𝔪 E m).im)) + 8 := fun a =>
    reg_row_bound L (freeZ 𝔪 E m) hz0 hz1 C₂ hC₂ (hdec _ hα1 hα2 hz0 hz1)
      (htail 𝔪 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h𝔪)) L _ hz0 hz1 hcη hL) a
  have hJ := reg_freeJ0_le L 𝔪 E m hm0 hY0 _ hS
  have hlog : Real.log (1 / (freeZ 𝔪 E m).im) ≤ Real.log 𝔪 + |Real.log c| := by
    have h1 : 1 / (freeZ 𝔪 E m).im ≤ 𝔪 / c := by
      rw [hzim, one_div_div]
      exact div_le_div_of_nonneg_left hm0.le hc hY
    calc Real.log (1 / (freeZ 𝔪 E m).im) ≤ Real.log (𝔪 / c) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log 𝔪 - Real.log c := Real.log_div hm0.ne' hc.ne'
      _ ≤ Real.log 𝔪 + |Real.log c| := by linarith [neg_le_abs (Real.log c)]
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hS0 : 0 ≤ 64 * C₂ * (4 + Real.log (1 / (freeZ 𝔪 E m).im)) + 8 := by
    have : 0 ≤ 4 + Real.log (1 / (freeZ 𝔪 E m).im) := by
      have : (1 : ℝ) ≤ 1 / (freeZ 𝔪 E m).im := by rw [le_div_iff₀ hz0]; linarith
      linarith [Real.log_nonneg this]
    positivity
  refine hJ.trans ?_
  have hc3 : c ^ 3 ≤ m.im ^ 3 := pow_le_pow_left₀ hc.le hY 3
  calc (64 * C₂ * (4 + Real.log (1 / (freeZ 𝔪 E m).im)) + 8) / m.im ^ 3
      ≤ (64 * C₂ * (4 + Real.log (1 / (freeZ 𝔪 E m).im)) + 8) / c ^ 3 :=
        div_le_div_of_nonneg_left hS0 (by positivity) hc3
    _ ≤ (64 * C₂ * (4 + Real.log 𝔪 + |Real.log c|) + 8) / c ^ 3 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 64 * C₂)
        linarith
    _ = (c ^ 3)⁻¹ * (64 * C₂ * (4 + Real.log 𝔪 + |Real.log c|) + 8) := by
        rw [div_eq_mul_inv, mul_comm]
    _ ≤ (c ^ 3)⁻¹ * ((64 * C₂ * (4 + |Real.log c|) + 8 + 64 * C₂) * (1 + Real.log 𝔪)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hK : 0 ≤ 64 * C₂ * (4 + |Real.log c|) + 8 := by positivity
        nlinarith [mul_nonneg hK hlog0]
    _ = c⁻¹ ^ 3 * (64 * C₂ * (4 + |Real.log c|) + 8 + 64 * C₂) * (1 + Real.log 𝔪) := by
        rw [inv_pow]; ring

end Anderson2D.PathWarm
