module

public import Anderson2D.Unif.Legs
public import Anderson2D.Flow.DerivCaps
public import Anderson2D.Flow.BaseGenerator
public import Anderson2D.Grid.CondMax

/-!
# The restart envelope of Section 18.2

From a restart node with `log max(|ν|, 1/y) ≤ i'`, the envelope (10.26) with coefficient one of
`i'` holds up to the stop, outside a conditionally small failure event.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists

noncomputable section

namespace Anderson2D.Unif

variable {l : ℕ} [NeZero l]

/-- (10.26) envelope: `log max(y, 1/y) ≤ t` and `log max(|ν|, 1) ≤ t + c`. -/
def EnvLe (d : RespData l) (t c : ℝ) : Prop :=
  ∀ x, max (d.y x) (1 / d.y x) ≤ Real.exp t ∧ max ‖d.ν x‖ 1 ≤ Real.exp (t + c)

open Anderson2D.Probe

section Helpers

variable {n : ℕ}

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem envelope_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem envelope_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-! ### The guard bounds on `log Im ν_a` -/

/-- The derivative of a real function read as a complex one. -/
private theorem envelope_fderiv_ofReal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} {Z : X} (hg : DifferentiableAt ℝ g Z) (v : X) :
    fderiv ℝ (fun Z' => ((g Z' : ℝ) : ℂ)) Z v = ((fderiv ℝ g Z v : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := g Z)).comp Z hg.hasFDerivAt
  have e : (fun Z' => ((g Z' : ℝ) : ℂ)) = Complex.ofRealCLM ∘ g := rfl
  rw [e, h.fderiv]
  rfl

/-- The second derivative of a real function read as a complex one. -/
private theorem envelope_iter_ofReal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} {Z : X} (hg : ContDiffAt ℝ 2 g Z) (m : Fin 2 → X) :
    iteratedFDeriv ℝ 2 (fun Z' => ((g Z' : ℝ) : ℂ)) Z m =
      ((iteratedFDeriv ℝ 2 g Z m : ℝ) : ℂ) := by
  have h := ContinuousLinearMap.iteratedFDeriv_comp_left Complex.ofRealCLM hg (i := 2) le_rfl
  have e : (fun Z' => ((g Z' : ℝ) : ℂ)) = Complex.ofRealCLM ∘ g := rfl
  rw [e, h]
  rfl


/-- `log y_a` is smooth at a state of the domain for `H₀ + diag Z`, `H₀` real symmetric. -/
private theorem envelope_logY_smooth {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' => Real.log (rootField' H0 E γ p' a).im) p := by
  obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
  have h1 : ContDiffAt ℝ 2 (fun p' => rootField' H0 E γ p' a) p :=
    (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) a).of_le
      (by exact WithTop.coe_le_coe.mpr le_top)
  have h2 : ContDiffAt ℝ 2 (fun p' => (rootField' H0 E γ p' a).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p h1
  obtain ⟨ν, q', hν⟩ := hp
  have hy : 0 < (rootField' H0 E γ p a).im := by
    rw [(rootField_eq' hH hν hγ).2]
    exact hν.1.2.2 a
  exact h2.log hy.ne'

/-- At a state of the guard for `H₀ + diag Z`, `H₀` real symmetric, `|∂_c log y_a|²` sums to at
most `Jγ/((1 − q)²β)` and the generator of `log y_a` is at most `C J √γ` (from (5.13), (5.14)
and (5.33)). -/
private theorem envelope_guard_facts' (q KV C8 : ℝ) (hq : 0 < q ∧ q < 1) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ J Ac : ℝ, 1 ≤ J →
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ), RealSym H0 →
      ∀ (E γ : ℝ) (Z : Site l → ℝ) (s : ℝ) (a : Site l),
      0 < γ → γ ≤ 1 → (Z, s) ∈ rootDomain' H0 E γ →
      RespGuard (stateData' H0 E γ (Z, s)) q J Ac KV C8 8 →
      (∑ c, (fderiv ℝ (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z
        (Pi.single c 1)) ^ 2 ≤ J * γ / ((1 - q) ^ 2 * remVar γ s)) ∧
      |deriv (fun s' => Real.log (rootField' H0 E γ (Z, s') a).im) s + remVar γ s / 2 *
          laplacianAt (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z| ≤
        Cs * J * Real.sqrt γ ∧
      (∑ c, (fderiv ℝ (fun Z' => (rootField' H0 E γ (Z', s) a).re) Z (Pi.single c 1)) ^ 2 ≤
        (rootField' H0 E γ (Z, s) a).im ^ 2 * (J * γ / ((1 - q) ^ 2 * remVar γ s))) ∧
      |deriv (fun s' => (rootField' H0 E γ (Z, s') a).re) s + remVar γ s / 2 *
          laplacianAt (fun Z' => (rootField' H0 E γ (Z', s) a).re) Z| ≤
        (rootField' H0 E γ (Z, s) a).im * (Cs * J * Real.sqrt γ) := by
  obtain ⟨Cs₀, hCs₀, hsup⟩ := resp_supNorm q KV C8 ⟨hq.1.le, hq.2⟩
  have h1q : 0 < 1 - q := by linarith [hq.2]
  refine ⟨Cs₀ + 1 / (2 * (1 - q) ^ 2), by positivity, ?_⟩
  intro J Ac hJ l _ H0 hH E γ Z s a hγ hγ1 hp hguard
  set p : (Site l → ℝ) × ℝ := (Z, s) with hpdef
  set d := stateData' H0 E γ p with hd
  have hp' := hp
  obtain ⟨ν, q', hν⟩ := hp'
  have hrf : rootField' H0 E γ p = ν := (rootField_eq' hH hν hγ).2
  have hβ : d.β = remVar γ s := rfl
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hm : d.m = 1 / γ := rfl
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hνd : IsPositiveRoot (respHam' H0 Z) E d.β d.ν := by
    change IsPositiveRoot (respHam' H0 Z) E (remVar γ s) (rootField' H0 E γ p)
    rw [hrf]
    exact hν.1
  have hG : d.G = (fieldPencil (respHam' H0 Z) E d.β d.ν)⁻¹ := rfl
  obtain ⟨-, t₁, t₂, ht₂, ht, hv, -⟩ :=
    hsup l (respHam' H0 Z) E J Ac d (envelope_herm hH Z) (envelope_real hH Z) hβ0 hm0 hJ hνd hG hguard
  obtain ⟨-, -, hwu, -⟩ := resp_white (envelope_herm hH Z) (envelope_real hH Z) d hm0 hβ0 hνd hG
    ⟨hq.1.le, hq.2⟩ hguard.1
  -- the white bound with `J₀ ≤ J`
  have hJ0 : ∑ b, d.mass b * d.D a b ^ 2 ≤ J := by
    refine le_trans ?_ hguard.2.1
    have hle := le_ciSup (Finite.bddAbove_range fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) *
      d.D a b ^ 2) a
    simpa [RespData.J] using hle
  have hu : ∑ j, ‖d.u j a‖ ^ 2 ≤ J * γ / (1 - q) ^ 2 := by
    refine (hwu a).trans ?_
    rw [hm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (∑ b, d.mass b * d.D a b ^ 2) * (1 - q) ^ 2 ≤ J * (1 - q) ^ 2 :=
      mul_le_mul_of_nonneg_right hJ0 (sq_nonneg _)
    field_simp
    nlinarith
  have hf := envelope_logY_smooth hH hγ hp a
  have hgZ : ContDiffAt ℝ 2 (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z :=
    hf.comp Z (contDiff_id.prodMk contDiff_const).contDiffAt
  have hφ : DifferentiableAt ℝ (fun s' => Real.log (rootField' H0 E γ (Z, s') a).im) s :=
    (hf.differentiableAt (by norm_num)).comp s
      ((differentiable_const _).prodMk differentiable_id).differentiableAt
  -- the noise coefficients: `√β ∂_c log y_a = Im u(c)_a`
  have hnoise : ∀ c, Real.sqrt d.β *
      fderiv ℝ (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z (Pi.single c 1) =
        (d.u c a).im := fun c => by
    have h := (logY_response' hH hγ hp c a).1
    simp only [noiseCoef] at h
    rw [envelope_fderiv_ofReal (hgZ.differentiableAt (by norm_num))] at h
    exact_mod_cast h
  -- the generator: `∂_s log y_a + (β/2) Δ log y_a = Im v_a − ½ ∑ (Im u)²`
  have hgen : deriv (fun s' => Real.log (rootField' H0 E γ (Z, s') a).im) s + remVar γ s / 2 *
      laplacianAt (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z =
        (d.v a).im - (∑ i, (d.u i a).im ^ 2) / 2 := by
    have h := (logY_response' hH hγ hp a a).2.1
    simp only [gen, show p.2 = s from rfl, show p.1 = Z from rfl] at h
    rw [(hφ.hasDerivAt.ofReal_comp).deriv] at h
    simp only [envelope_iter_ofReal hgZ] at h
    unfold laplacianAt
    norm_cast at h
    convert h using 6
    congr!
  refine ⟨?_, ?_, ?_⟩
  · have hterm : ∀ c, (fderiv ℝ (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z
        (Pi.single c 1)) ^ 2 ≤ ‖d.u c a‖ ^ 2 / d.β := fun c => by
      rw [le_div_iff₀ hβ0]
      have h1 := hnoise c
      have h2 : (d.u c a).im ^ 2 ≤ ‖d.u c a‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
      have h3 : (Real.sqrt d.β) ^ 2 = d.β := Real.sq_sqrt hβ0.le
      have h4 : (d.u c a).im ^ 2 =
          d.β * (fderiv ℝ (fun Z' => Real.log (rootField' H0 E γ (Z', s) a).im) Z
            (Pi.single c 1)) ^ 2 := by
        rw [← h1, mul_pow, h3]
      linarith
    refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
    rw [← Finset.sum_div, ← hβ, ← div_div]
    exact div_le_div_of_nonneg_right hu hβ0.le
  · rw [hgen]
    have hv1 : |(d.v a).im| ≤ Cs₀ * J * Real.sqrt γ := by
      refine (Complex.abs_im_le_norm _).trans ((hv a).trans ?_)
      have : Cs₀ * J / Real.sqrt d.m = Cs₀ * J * Real.sqrt γ := by
        rw [hm, one_div, Real.sqrt_inv, div_inv_eq_mul]
      linarith
    have hu2 : ∑ i, (d.u i a).im ^ 2 ≤ J * γ / (1 - q) ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hu
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have hu0 : 0 ≤ ∑ i, (d.u i a).im ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hγs : γ ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith)
    have hJγ : J * γ / (1 - q) ^ 2 ≤ J * Real.sqrt γ / (1 - q) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hγs (by linarith)) (sq_nonneg _)
    have e : (Cs₀ + 1 / (2 * (1 - q) ^ 2)) * J * Real.sqrt γ =
        Cs₀ * J * Real.sqrt γ + J * Real.sqrt γ / (1 - q) ^ 2 / 2 := by
      field_simp
    rw [e, abs_le]
    constructor <;> linarith [abs_le.1 hv1]
  · -- the real part of the field: `√β ∂_c Re ν_a = y_a Re u(c)_a`, generator `y_a Re v_a`
    have hy0 : 0 < d.y a := by
      change 0 < (rootField' H0 E γ p a).im
      rw [hrf]
      exact hν.1.2.2 a
    have hνs : ContDiffAt ℝ 2 (fun p' => rootField' H0 E γ p' a) p := by
      obtain ⟨ho, hs⟩ := (rootField_smooth' (l := l) E γ hγ).1 H0 hH
      exact (contDiffAt_pi.1 (hs.contDiffAt (ho.mem_nhds hp)) a).of_le
        (by exact WithTop.coe_le_coe.mpr le_top)
    have hνZ : ContDiffAt ℝ 2 (fun Z' => rootField' H0 E γ (Z', s) a) Z :=
      hνs.comp Z (contDiff_id.prodMk contDiff_const).contDiffAt
    have hνt : DifferentiableAt ℝ (fun s' => rootField' H0 E γ (Z, s') a) s :=
      (hνs.differentiableAt (by norm_num)).comp s
        ((differentiable_const _).prodMk differentiable_id).differentiableAt
    have hreD : ∀ v : Site l → ℝ,
        fderiv ℝ (fun Z' => (rootField' H0 E γ (Z', s) a).re) Z v =
          (fderiv ℝ (fun Z' => rootField' H0 E γ (Z', s) a) Z v).re := fun v => by
      have h := Complex.reCLM.hasFDerivAt.comp Z (hνZ.differentiableAt (by norm_num)).hasFDerivAt
      rw [show (fun Z' => (rootField' H0 E γ (Z', s) a).re) =
        Complex.reCLM ∘ fun Z' => rootField' H0 E γ (Z', s) a from rfl, h.fderiv]
      rfl
    have hreI : ∀ m : Fin 2 → Site l → ℝ,
        iteratedFDeriv ℝ 2 (fun Z' => (rootField' H0 E γ (Z', s) a).re) Z m =
          (iteratedFDeriv ℝ 2 (fun Z' => rootField' H0 E γ (Z', s) a) Z m).re := fun m => by
      have h := ContinuousLinearMap.iteratedFDeriv_comp_left Complex.reCLM hνZ (i := 2) le_rfl
      rw [show (fun Z' => (rootField' H0 E γ (Z', s) a).re) =
        Complex.reCLM ∘ fun Z' => rootField' H0 E γ (Z', s) a from rfl, h]
      rfl
    have hreT : deriv (fun s' => (rootField' H0 E γ (Z, s') a).re) s =
        (deriv (fun s' => rootField' H0 E γ (Z, s') a) s).re := by
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hνt.hasDerivAt
      exact h.deriv
    have hnoiseR : ∀ c, Real.sqrt d.β *
        fderiv ℝ (fun Z' => (rootField' H0 E γ (Z', s) a).re) Z (Pi.single c 1) =
          d.y a * (d.u c a).re := fun c => by
      have h := congrArg Complex.re (rootField_response' hH hγ hp c a).1
      simp only [noiseCoef, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at h
      rw [hreD]
      exact h
    have hgenR : deriv (fun s' => (rootField' H0 E γ (Z, s') a).re) s + remVar γ s / 2 *
        laplacianAt (fun Z' => (rootField' H0 E γ (Z', s) a).re) Z = d.y a * (d.v a).re := by
      have h := congrArg Complex.re (rootField_response' hH hγ hp a a).2
      simp only [gen, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.re_sum] at h
      rw [hreT]
      unfold laplacianAt
      simp only [hreI]
      convert h using 6
      congr!
    refine ⟨?_, ?_⟩
    · have hterm : ∀ c, (fderiv ℝ (fun Z' => (rootField' H0 E γ (Z', s) a).re) Z
          (Pi.single c 1)) ^ 2 ≤ d.y a ^ 2 * (‖d.u c a‖ ^ 2 / d.β) := fun c => by
        rw [← mul_div_assoc, le_div_iff₀ hβ0]
        have h1 := hnoiseR c
        have h2 : (d.u c a).re ^ 2 ≤ ‖d.u c a‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
        have h3 : (Real.sqrt d.β) ^ 2 = d.β := Real.sq_sqrt hβ0.le
        have h4 : d.y a ^ 2 * (d.u c a).re ^ 2 =
            d.β * (fderiv ℝ (fun Z' => (rootField' H0 E γ (Z', s) a).re) Z
              (Pi.single c 1)) ^ 2 := by
          rw [← mul_pow, ← h1, mul_pow, h3]
        nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (d.y a))]
      refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_div]
      change d.y a ^ 2 * ((∑ i, ‖d.u i a‖ ^ 2) / d.β) ≤
        d.y a ^ 2 * (J * γ / ((1 - q) ^ 2 * remVar γ s))
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← hβ, ← div_div]
      exact div_le_div_of_nonneg_right hu hβ0.le
    · rw [hgenR]
      have hv1 : |(d.v a).re| ≤ Cs₀ * J * Real.sqrt γ := by
        refine (Complex.abs_re_le_norm _).trans ((hv a).trans ?_)
        have : Cs₀ * J / Real.sqrt d.m = Cs₀ * J * Real.sqrt γ := by
          rw [hm, one_div, Real.sqrt_inv, div_inv_eq_mul]
        linarith
      have hCs : Cs₀ * J * Real.sqrt γ ≤ (Cs₀ + 1 / (2 * (1 - q) ^ 2)) * J * Real.sqrt γ := by
        have : 0 ≤ 1 / (2 * (1 - q) ^ 2) * J * Real.sqrt γ := by positivity
        nlinarith
      rw [abs_mul, abs_of_pos hy0]
      exact mul_le_mul_of_nonneg_left (hv1.trans hCs) hy0.le

/-! ### Node times and step variances -/

section Times


/-- Node times are monotone on `ℕ`. -/
private theorem envelope_time_mono (g : GridNodes n) : Monotone (gridTime g) := fun _ _ hab =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

/-- Node times are nonnegative. -/
private theorem envelope_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := envelope_time_mono g (Nat.zero_le k)
  have h0 : gridTime g 0 = 0 := by
    unfold gridTime
    simpa using g.time_zero
  linarith

/-- The step variance is the drop of `β = γ e^{−s}` over the step, on all of `ℕ`. -/
private theorem envelope_stepVar_eq (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
  unfold GridNodes.stepVarN
  split_ifs with h
  · unfold GridNodes.stepVar gridTime
    congr 3
    · ext
      simp [min_eq_left h.le]
    · ext
      simp [min_eq_left (Nat.succ_le_of_lt h)]
  · have h1 : gridTime g k = gridTime g (k + 1) := by
      unfold gridTime
      congr 2
      omega
    rw [h1, sub_self]

/-- A time step is at most the mesh. -/
private theorem envelope_step_le_mesh (g : GridNodes n) (k : ℕ) :
    gridTime g (k + 1) - gridTime g k ≤ g.mesh := by
  have hnn : 0 ≤ g.mesh := by
    unfold GridNodes.mesh
    exact Real.iSup_nonneg fun i => sub_nonneg.2 (g.strictMono.monotone Fin.castSucc_lt_succ.le)
  by_cases h : k < n
  · have e : gridTime g (k + 1) - gridTime g k =
        g.time (Fin.succ ⟨k, h⟩) - g.time (Fin.castSucc ⟨k, h⟩) := by
      unfold gridTime
      congr 2
      · ext
        simp [min_eq_left (Nat.succ_le_of_lt h)]
      · ext
        simp [min_eq_left h.le]
    rw [e]
    exact le_ciSup (Finite.bddAbove_range
      (fun i : Fin n => g.time i.succ - g.time i.castSucc)) ⟨k, h⟩
  · have h1 : gridTime g k = gridTime g (k + 1) := by
      unfold gridTime
      congr 2
      omega
    rw [h1, sub_self]
    exact hnn

/-- `0 ≤ v_k ≤ γ (s_{k+1} − s_k)`. -/
private theorem envelope_stepVar_le (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * (gridTime g (k + 1) - gridTime g k) := by
  rw [envelope_stepVar_eq]
  have hmono := envelope_time_mono g (Nat.le_succ k)
  have h0 := envelope_time_nonneg g k
  set s := gridTime g k
  set s' := gridTime g (k + 1)
  have he : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (-(s' - s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 - (s' - s) ≤ Real.exp (-(s' - s)) := by
    linarith [Real.add_one_le_exp (-(s' - s))]
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 0 < Real.exp (-s) := Real.exp_pos _
  unfold remVar
  rw [he]
  constructor
  · have : 0 ≤ Real.exp (-s) * (1 - Real.exp (-(s' - s))) := mul_nonneg h4.le (by linarith)
    nlinarith
  · have : Real.exp (-s) * (1 - Real.exp (-(s' - s))) ≤ 1 * (s' - s) :=
      mul_le_mul h3 (by linarith) (by linarith) zero_le_one
    nlinarith

/-- `Σ_{k ∈ [a, b)} (s_{k+1} − s_k) = s_b − s_a`. -/
private theorem envelope_sum_step (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (gridTime g (k + 1) - gridTime g k) = gridTime g b - gridTime g a :=
  Finset.sum_Ico_sub (gridTime g) hab

/-- `Σ_{k ∈ [a, b)} v_k ≤ γ`. -/
private theorem envelope_sum_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) {a b : ℕ}
    (hab : a ≤ b) : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k ≤ γ := by
  have e : ∑ k ∈ Finset.Ico a b, g.stepVarN γ k =
      (-remVar γ (gridTime g b)) - (-remVar γ (gridTime g a)) := by
    rw [← Finset.sum_Ico_sub (fun k => -remVar γ (gridTime g k)) hab]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [envelope_stepVar_eq]
    ring
  rw [e]
  have h1 : 0 ≤ remVar γ (gridTime g b) := mul_nonneg hγ (Real.exp_pos _).le
  have h2 : remVar γ (gridTime g a) ≤ γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (envelope_time_nonneg g a))
    nlinarith
  linarith

/-- `v_k / β_{k+1} ≤ 3 (s_{k+1} − s_k)` for steps of length at most `1/2`. -/
private theorem envelope_stepVar_div (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (k : ℕ)
    (h1 : gridTime g (k + 1) - gridTime g k ≤ 1 / 2) :
    g.stepVarN γ k / remVar γ (gridTime g (k + 1)) ≤ 3 * (gridTime g (k + 1) - gridTime g k) := by
  have hβ : 0 < remVar γ (gridTime g (k + 1)) := mul_pos hγ (Real.exp_pos _)
  rw [div_le_iff₀ hβ, envelope_stepVar_eq]
  set s := gridTime g k
  set s' := gridTime g (k + 1)
  have hmono : s ≤ s' := envelope_time_mono g (Nat.le_succ k)
  unfold remVar
  have he : Real.exp (-s) = Real.exp (-s') * Real.exp (s' - s) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have h2 : Real.exp (s' - s) ≤ 1 + (s' - s) * Real.exp (s' - s) := by
    have := Real.add_one_le_exp (-(s' - s))
    have h3 : Real.exp (-(s' - s)) * Real.exp (s' - s) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (s' - s)]
  have h4 : Real.exp (s' - s) ≤ 3 := by
    have h5 := Real.add_one_le_exp (-(s' - s))
    have h3 : Real.exp (-(s' - s)) * Real.exp (s' - s) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (s' - s)]
  have h6 : 0 < γ * Real.exp (-s') := mul_pos hγ (Real.exp_pos _)
  have h7 : (s' - s) * Real.exp (s' - s) ≤ (s' - s) * 3 :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  nlinarith



end Times


/-! ### The frozen process and the box indicator -/

section Frozen

variable {ι : Type} [Fintype ι] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Classical in
omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen process. -/
private theorem envelope_succ (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) =
      if (frozenSeq g γ G x k₀ z₀ ω m).1 = true ∧
          (frozenSeq g γ G x k₀ z₀ ω m).2 ∈ G (k₀ + m) ∧
          ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
        (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
          Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m))
      else (false, (frozenSeq g γ G x k₀ z₀ ω m).2) :=
  rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An active step with a bounded draw moves the frozen process. -/
private theorem envelope_move (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (true, (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)) := by
  rw [envelope_succ, ite_eq_left ⟨hact.1, hact.2, hbox⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the frozen process stays and dies. -/
private theorem envelope_stay (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    frozenSeq g γ G x k₀ z₀ ω (m + 1) = (false, (frozenSeq g γ G x k₀ z₀ ω m).2) := by
  rw [envelope_succ, ite_eq_right fun h' => h ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive at `j`: every earlier step was active with a bounded draw. -/
private theorem envelope_alive (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (j : ℕ)
    (h : (frozenSeq g γ G x k₀ z₀ ω j).1 = true) :
    ∀ t < j, frozenActive g γ G x k₀ z₀ t ω ∧ ∀ y, |drawAt ω (k₀ + t) y| ≤ x := by
  induction j with
  | zero => intro t ht; omega
  | succ j ih =>
    have hj : frozenActive g γ G x k₀ z₀ j ω ∧ ∀ y, |drawAt ω (k₀ + j) y| ≤ x := by
      by_contra hc
      rw [envelope_stay g γ G x k₀ z₀ ω j hc] at h
      exact Bool.false_ne_true h
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
    · exact ih hj.1.1 t ht
    · exact ht ▸ hj

omit [Fintype ι] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem envelope_drawAt_meas (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace ι n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The box indicator is Borel. -/
private theorem envelope_boxInd_meas (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

/-- A box-truncated coordinate of a standard Gaussian vector has mean `0`. -/
private theorem envelope_integral_boxInd (x : ℝ) (y : ι) :
    ∫ w, boxInd x w * w y ∂stdGauss ι = 0 := by
  have hneg : MeasurePreserving (fun w : ι → ℝ => -w) (stdGauss ι) (stdGauss ι) := by
    have h1 : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    exact measurePreserving_pi _ _ fun _ => h1
  have hemb : MeasurableEmbedding (fun w : ι → ℝ => -w) :=
    (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding
  have h := hneg.integral_comp hemb (fun w => boxInd x w * w y)
  have hb : ∀ w : ι → ℝ, boxInd x (-w) = boxInd x w := fun w => by simp [boxInd, abs_neg]
  simp only [hb, Pi.neg_apply, mul_neg, integral_neg] at h
  linarith

/-- A linear functional of a box-truncated Gaussian step has mean `0` given the past. -/
private theorem envelope_lin_condExp (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : ℕ) (x c Kb : ℝ) (A : GridSpace ι n Ωs → ι → ℝ) (hA : Measurable[gridPast k] A)
    (hAb : ∀ ω y, |A ω y| ≤ Kb) :
    (gridMeasure P)[fun ω => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y |
      gridPast k] =ᵐ[gridMeasure P] 0 := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  by_cases h : k < n
  · set f : (ι → ℝ) → (ι → ℝ) → ℝ := fun a w => boxInd x w * c * ∑ y, a y * w y with hf
    have hd : ∀ ω : GridSpace ι n Ωs, drawAt ω k = ω.2.1 ⟨k, h⟩ := fun ω => dite_eq_left h
    have hfm : Measurable (Function.uncurry f) := by
      refine (((envelope_boxInd_meas x).comp measurable_snd).mul_const c).mul ?_
      exact Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp measurable_fst).mul
          ((measurable_pi_apply y).comp measurable_snd)
    have hG : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 ⟨k, h⟩ :=
      (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    have hbd : ∀ ω, |f (A ω) (ω.2.1 ⟨k, h⟩)| ≤ |c| * ∑ y : ι, Kb * max x 0 := fun ω => by
      simp only [hf, boxInd]
      split_ifs with hb
      · rw [one_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun y _ => ?_)) (abs_nonneg _)
        rw [abs_mul]
        exact mul_le_mul (hAb ω y) ((hb y).trans (le_max_left _ _)) (abs_nonneg _)
          ((abs_nonneg _).trans (hAb ω y))
      · rw [zero_mul, zero_mul, abs_zero]
        refine mul_nonneg (abs_nonneg _)
          (Finset.sum_nonneg fun y _ => mul_nonneg ?_ (le_max_right _ _))
        exact (abs_nonneg _).trans (hAb ω y)
    have hint : Integrable (fun ω => f (A ω) (ω.2.1 ⟨k, h⟩)) (gridMeasure P) :=
      Integrable.of_bound
        (hfm.comp ((hA.mono (gridPast_le _) le_rfl).prodMk hG)).aestronglyMeasurable
        _ (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hbd ω))
    have hce := grid_freeze P ⟨k, h⟩ A hA f hfm hint
    have e : (fun ω => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y) =
        fun ω => f (A ω) (ω.2.1 ⟨k, h⟩) := funext fun ω => by simp only [hf, hd]
    rw [e]
    refine hce.trans (ae_of_all _ fun ω => ?_)
    simp only [hf, Pi.zero_apply]
    have hint2 : ∀ y, Integrable (fun w : ι → ℝ => boxInd x w * w y) (stdGauss ι) := fun y => by
      refine Integrable.of_bound
        ((envelope_boxInd_meas x).mul (measurable_pi_apply y)).aestronglyMeasurable
        (max x 0) (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      unfold boxInd
      split_ifs with hb
      · rw [one_mul]; exact (hb y).trans (le_max_left _ _)
      · simp
    have e2 : (fun w : ι → ℝ => boxInd x w * c * ∑ y, A ω y * w y) =
        fun w => ∑ y, (c * A ω y) * (boxInd x w * w y) := funext fun w => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [e2, integral_finsetSum _ fun y _ => (hint2 y).const_mul _]
    exact Finset.sum_eq_zero fun y _ => by
      rw [integral_const_mul, envelope_integral_boxInd, mul_zero]
  · have e : (fun ω : GridSpace ι n Ωs => boxInd x (drawAt ω k) * c * ∑ y, A ω y * drawAt ω k y) =
        fun ω => boxInd x (drawAt ω k) * c * 0 := funext fun ω => by
      simp [drawAt, dite_eq_right h]
    rw [e]
    simp only [mul_zero]
    rw [show (fun _ : GridSpace ι n Ωs => (0 : ℝ)) = 0 from rfl, condExp_zero]



omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An active step with a bounded draw moves the value of the frozen process. -/
private theorem envelope_move2 (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (hact : frozenActive g γ G x k₀ z₀ m ω) (hbox : ∀ y, |drawAt ω (k₀ + m) y| ≤ x) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ G x k₀ z₀ ω m).2 +
      Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) := by
  rw [envelope_move g γ G x k₀ z₀ ω m hact hbox]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Otherwise the value of the frozen process stays. -/
private theorem envelope_stay2 (g : GridNodes n) (γ : ℝ) (G : ℕ → Set (ι → ℝ)) (x : ℝ) (k₀ : ℕ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (ω : GridSpace ι n Ωs) (m : ℕ)
    (h : ¬(frozenActive g γ G x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x)) :
    (frozenSeq g γ G x k₀ z₀ ω (m + 1)).2 = (frozenSeq g γ G x k₀ z₀ ω m).2 := by
  rw [envelope_stay g γ G x k₀ z₀ ω m h]

/-- A draw in the box of half-width `x`, scaled by `√v`, has sup norm at most `√v · x`. -/
private theorem envelope_norm_le (v : ℝ) {x : ℝ} (hx : 0 ≤ x) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    ‖Real.sqrt v • w‖ ≤ Real.sqrt v * x := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx).2 fun y => ?_)
    (Real.sqrt_nonneg v)
  rw [Real.norm_eq_abs]
  exact hw y

/-- The segment from `b` to `b + √v • w`, with `w` in the box, stays in the closed ball of radius
`√v · x`. -/
private theorem envelope_mem_ball (b : ι → ℝ) (v : ℝ) {x u : ℝ} (hx : 0 ≤ x)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) {w : ι → ℝ} (hw : ∀ y, |w y| ≤ x) :
    b + u • (Real.sqrt v • w) ∈ Metric.closedBall b (Real.sqrt v * x) := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (envelope_norm_le v hx hw)

/-- Mean value bound: on a closed ball inside `U` where `‖DF‖ ≤ K`, `|F(y) − F(b)| ≤ K r`. -/
private theorem envelope_incr_le {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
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

/-- A function `F(θ, Z)` that is Borel jointly, at measurable `θ` and `Z`, is measurable. -/
private theorem envelope_meas2 {α Θ X : Type*} {mα : MeasurableSpace α} [MeasurableSpace Θ]
    [MeasurableSpace X] {F : Θ → X → ℝ} (hF : Measurable fun p : Θ × X => F p.1 p.2)
    {a : α → Θ} {b : α → X} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => F (a x) (b x) :=
  hF.comp (ha.prodMk hb)

open scoped Classical in
/-- The frozen process whose guard depends on the history through a parameter `θ` measurable
for the past at the start node is adapted, and its active events are predictable. -/
private theorem envelope_adapted {Θ : Type*} [MeasurableSpace Θ] (g : GridNodes n) (γ : ℝ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    (x : ℝ) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ) (hθ : Measurable[gridPast k₀] θ)
    (z₀ : GridSpace ι n Ωs → ι → ℝ) (hz₀ : Measurable[gridPast k₀] z₀) (m : ℕ) :
    Measurable[gridPast (k₀ + m)] (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) ∧
    MeasurableSet[gridPast (k₀ + m)] {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ m ω} := by
  have hmem : ∀ j (Zj : GridSpace ι n Ωs → ι → ℝ), Measurable[gridPast (k₀ + j)] Zj →
      MeasurableSet[gridPast (k₀ + j)] {ω | Zj ω ∈ G (θ ω) (k₀ + j)} := fun j Zj hZj =>
    ((hθ.mono (gridPast_mono (Nat.le_add_right k₀ j)) le_rfl).prodMk hZj) (hG (k₀ + j))
  have key : Measurable[gridPast (k₀ + m)] (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) ∧
      MeasurableSet[gridPast (k₀ + m)]
        {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true} := by
    induction m with
    | zero => exact ⟨hz₀, @MeasurableSet.const _ (gridPast (k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + m) ≤ gridPast (k₀ + (m + 1)) :=
        gridPast_mono (Nat.le_succ _)
      have hgm := hmem m _ ih.1
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + (m + 1))
      have hZ : Measurable (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2) :=
        ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + m)) :=
        envelope_drawAt_meas (k₀ + m)
      have hbox : MeasurableSet
          {ω : GridSpace ι n Ωs | ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hstep : MeasurableSet
          {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} :=
        (hle _ ih.2).inter ((hle _ hgm).inter hbox)
      have hval : (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).2) = fun ω =>
          if (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
              (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
              ∀ y, |drawAt ω (k₀ + m) y| ≤ x then
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 +
              Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m)
          else (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 := by
        funext ω
        rw [envelope_succ]
        split_ifs <;> rfl
      have halive : {ω | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true} =
          {ω : GridSpace ι n Ωs | (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).1 = true ∧
            (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ G (θ ω) (k₀ + m) ∧
            ∀ y, |drawAt ω (k₀ + m) y| ≤ x} := by
        ext ω
        change (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω (m + 1)).1 = true ↔ _
        rw [envelope_succ]
        split_ifs with h
        · exact iff_of_true rfl h
        · exact iff_of_false id h
      refine ⟨?_, halive ▸ hstep⟩
      rw [hval]
      exact Measurable.ite hstep
        (hZ.add (hdraw.const_smul (Real.sqrt (g.stepVarN γ (k₀ + m))))) hZ
  exact ⟨key.1, key.2.inter (hmem m _ key.1)⟩

open scoped Classical in
/-- Conditioning on the past at node `k`, for an observable `F(θ, ·)` whose parameter `θ` is
measurable for the past: on a past event `A` on which the ball conditions hold at `Z`, the
conditional mean of the frozen increment `D` is `(v/2) ΔF(θ, Z)` on `A` up to
`K · taylorErr(|ι|, v, x)`. -/
private theorem envelope_cond {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (k : Fin n) (θ : GridSpace ι n Ωs → Θ)
    (hθ : Measurable[gridPast k] θ) (Z : GridSpace ι n Ωs → ι → ℝ)
    (hZ : Measurable[gridPast k] Z) (A : Set (GridSpace ι n Ωs))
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
  have hFt : ∀ t, Measurable (F t) := fun t => envelope_meas2 hFm measurable_const measurable_id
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
      envelope_meas2 hFm (by fun_prop) (by fun_prop)
    have h2 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) => F q.1.2.1 q.1.2.2 :=
      envelope_meas2 hFm (by fun_prop) (by fun_prop)
    have h3 : Measurable fun q : (ℝ × Θ × (ι → ℝ)) × (ι → ℝ) =>
        if q.2 ∈ gaussFreezeSet x then F q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2)
        else F q.1.2.1 q.1.2.2 :=
      Measurable.ite (hfreeze.preimage measurable_snd) h1 h2
    exact (measurable_fst.comp measurable_fst).mul (h3.sub h2)
  -- on `A` the one-step increment is bounded by `K √v x`, at every draw
  have hstep : ∀ ω ∈ A, ∀ w : ι → ℝ,
      |(if w ∈ gaussFreezeSet x then F (θ ω) (Z ω + Real.sqrt v • w) else F (θ ω) (Z ω)) -
        F (θ ω) (Z ω)| ≤ K * (Real.sqrt v * x) := by
    intro ω hω w
    split_ifs with hw
    · have hmem := envelope_mem_ball (Z ω) v hx0 (Set.right_mem_Icc.2 zero_le_one) hw
      rw [one_smul] at hmem
      exact envelope_incr_le (hU _) (hF _) (hball ω hω) (hK ω hω) hmem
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
    refine Integrable.of_bound (Measurable.ite hfreeze ((hFt _).comp (by fun_prop))
      measurable_const).aestronglyMeasurable (K * (Real.sqrt v * x) + |F (θ ω) (Z ω)|)
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ _)).trans
      (add_le_add (hstep ω hmem w) le_rfl)
  rw [integral_congr_ae (ae_of_all _ hYω), integral_sub hint2 (integrable_const _), integral_const,
    probReal_univ, one_smul]
  exact gaussStep_taylor (hU _) (hF _) (Z ω) hv hx (hball ω hmem) (hK ω hmem)

open scoped Classical in
/-- On an active step of the frozen process whose guard and observable depend on a parameter `θ`
measurable for the past at the start node, the conditional mean of the increment is
`(v_k/2)ΔF_{k+1}(θ, Z_j)` up to `K · taylorErr(|ι|, v_k, x)`. -/
private theorem envelope_condMean {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    {x K : ℝ} (hx : 1 ≤ x) (hK0 : 0 ≤ K) (k₀ : ℕ) (θ : GridSpace ι n Ωs → Θ)
    (hθ : Measurable[gridPast k₀] θ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (hz₀ : Measurable[gridPast k₀] z₀) (F : Θ → ℕ → (ι → ℝ) → ℝ)
    (hFm : ∀ k, Measurable fun p : Θ × (ι → ℝ) => F p.1 k p.2) (U : Θ → ℕ → Set (ι → ℝ))
    (hU : ∀ t k, IsOpen (U t k)) (hF : ∀ t k, ContDiffOn ℝ 3 (F t k) (U t k)) (j : ℕ)
    (hball : ∀ ω, ∀ z ∈ G (θ ω) (k₀ + j),
      Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x) ⊆ U (θ ω) (k₀ + j + 1))
    (hK : ∀ ω, ∀ z ∈ G (θ ω) (k₀ + j),
      ∀ z' ∈ Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + j)) * x), ∀ i ∈ Finset.Icc 1 3,
        ‖iteratedFDeriv ℝ i (F (θ ω) (k₀ + j + 1)) z'‖ ≤ K) :
    ∀ᵐ ω ∂gridMeasure P, frozenActive g γ (G (θ ω)) x k₀ z₀ j ω →
      |(gridMeasure P)[fun ω' =>
          F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 -
          F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2 | gridPast (k₀ + j)] ω -
        g.stepVarN γ (k₀ + j) / 2 *
          laplacianAt (F (θ ω) (k₀ + j + 1)) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2| ≤
      K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + j)) x := by
  have hx0 : 0 ≤ x := by linarith
  have hv : 0 ≤ g.stepVarN γ (k₀ + j) := (envelope_stepVar_le g hγ.le _).1
  by_cases h : k₀ + j < n
  · obtain ⟨hZ, hA⟩ := envelope_adapted g γ G hG x k₀ θ hθ z₀ hz₀ j
    refine envelope_cond P ⟨k₀ + j, h⟩ θ (hθ.mono (gridPast_mono (Nat.le_add_right k₀ j)) le_rfl)
      (fun ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2) hZ
      {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} hA (F := fun t => F t (k₀ + j + 1)) (hFm _)
      (U := fun t => U t (k₀ + j + 1)) (fun t => hU t _) (fun t => hF t _) hv hx hK0
      (fun ω hω => hball ω _ hω.2) (fun ω hω => hK ω _ hω.2) _ fun ω => ?_
    have hd : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, h⟩ := dite_eq_left h
    by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ j ω
    · rw [Set.indicator_of_mem
        (show ω ∈ {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} from hact), one_mul]
      by_cases hbox : ∀ y, |drawAt ω (k₀ + j) y| ≤ x
      · rw [envelope_move2 g γ (G (θ ω)) x k₀ z₀ ω j hact hbox, ite_eq_left, hd]
        exact hd ▸ hbox
      · rw [envelope_stay2 g γ (G (θ ω)) x k₀ z₀ ω j fun h' => hbox h'.2, ite_eq_right]
        exact hd ▸ hbox
    · rw [Set.indicator_of_notMem
        (show ω ∉ {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ j ω} from hact),
        zero_mul, envelope_stay2 g γ (G (θ ω)) x k₀ z₀ ω j fun h' => hact h'.1, sub_self]
  · have hv0 : g.stepVarN γ (k₀ + j) = 0 := by rw [GridNodes.stepVarN, dite_eq_right h]
    have hinc : (fun ω' => F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 -
        F (θ ω') (k₀ + j + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2) = 0 := by
      funext ω'
      have hstay : (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (j + 1)).2 =
          (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' j).2 := by
        by_cases hm : frozenActive g γ (G (θ ω')) x k₀ z₀ j ω' ∧
            ∀ y, |drawAt ω' (k₀ + j) y| ≤ x
        · rw [envelope_move2 g γ (G (θ ω')) x k₀ z₀ ω' j hm.1 hm.2, hv0, Real.sqrt_zero, zero_smul,
            add_zero]
        · exact envelope_stay2 g γ (G (θ ω')) x k₀ z₀ ω' j hm
      rw [hstay, sub_self, Pi.zero_apply]
    refine Filter.Eventually.of_forall fun ω _ => ?_
    rw [hinc, condExp_zero, Pi.zero_apply, hv0, zero_div, zero_mul, sub_self, abs_zero]
    refine mul_nonneg hK0 ?_
    unfold taylorErr gaussTail
    have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) (3 / 2)
    have h1 := Real.rpow_nonneg (le_refl (0 : ℝ)) (3 / 2)
    positivity

/-- The partial derivative `∂_y F(θ, ·)` agrees, wherever `F(θ, ·)` is differentiable, with a
function that is Borel jointly in `(θ, Z)` (the lower limit of the difference quotients). -/
private theorem envelope_fderiv_meas [DecidableEq ι] {Θ : Type*} [MeasurableSpace Θ]
    (F : Θ → (ι → ℝ) → ℝ)
    (hF : Measurable fun p : Θ × (ι → ℝ) => F p.1 p.2) (y : ι) :
    ∃ Φ : Θ × (ι → ℝ) → ℝ, Measurable Φ ∧ ∀ t Z, DifferentiableAt ℝ (F t) Z →
      Φ (t, Z) = fderiv ℝ (F t) Z (Pi.single y 1) := by
  classical
  refine ⟨fun p => Filter.liminf (fun i : ℕ => ((i : ℝ) + 1) *
    (F p.1 (p.2 + (1 / ((i : ℝ) + 1)) • (Pi.single y 1 : ι → ℝ)) - F p.1 p.2)) Filter.atTop,
    ?_, ?_⟩
  · refine Measurable.liminf fun i => measurable_const.mul ((envelope_meas2 hF measurable_fst
      (by fun_prop)).sub hF)
  · intro t Z hd
    have hl : HasDerivAt (fun u : ℝ => Z + u • (Pi.single y 1 : ι → ℝ)) (Pi.single y 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single y 1 : ι → ℝ)).const_add Z
    have hd' : HasFDerivAt (F t) (fderiv ℝ (F t) Z)
        ((fun u : ℝ => Z + u • (Pi.single y 1 : ι → ℝ)) 0) := by
      simp only [zero_smul, add_zero]
      exact hd.hasFDerivAt
    have h1 := hd'.comp_hasDerivAt (0 : ℝ) hl
    have h2 := h1.tendsto_slope_zero
    have h3 : Filter.Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) Filter.atTop
        (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall fun i =>
          (show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity).ne'⟩
    have h4 := h2.comp h3
    dsimp only
    refine Filter.Tendsto.liminf_eq (h4.congr fun i => ?_)
    simp only [Function.comp_apply, zero_add, smul_eq_mul, one_div, inv_inv, zero_smul, add_zero]


end Frozen

/-! ### One label -/

section Label

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)]

/-- A linear functional on `ι → ℝ` in coordinates. -/
private theorem envelope_clm_apply (L : (ι → ℝ) →L[ℝ] ℝ) (ξ : ι → ℝ) :
    L ξ = ∑ y, L (Pi.single y 1) * ξ y := by
  have e : ξ = ∑ y, ξ y • (Pi.single y 1 : ι → ℝ) := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, map_smul, mul_comm]

/-- A coordinate of a linear functional is at most its norm. -/
private theorem envelope_clm_coord (L : (ι → ℝ) →L[ℝ] ℝ) (y : ι) : |L (Pi.single y 1)| ≤ ‖L‖ := by
  have h := L.le_opNorm (Pi.single y 1)
  rw [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- On a box `‖ξ‖_∞ ≤ x`, a linear functional is at most `‖L‖ x`. -/
private theorem envelope_clm_box (L : (ι → ℝ) →L[ℝ] ℝ) {ξ : ι → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hξ : ∀ y, |ξ y| ≤ x) : |∑ y, L (Pi.single y 1) * ξ y| ≤ ‖L‖ * x := by
  rw [← envelope_clm_apply, ← Real.norm_eq_abs]
  refine (L.le_opNorm ξ).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg hx).2 fun y => by rw [Real.norm_eq_abs]; exact hξ y



set_option maxHeartbeats 1000000 in
-- the proof assembles the pathwise and the probabilistic parts in one context
open scoped Classical in
/-- One label on one prefix, conditional on an event `A` of the past at the start node: with the
guard and the observable depending on the history through a parameter `θ` measurable for the
past at the start node, the maximal bound for `F_k(θ, ·)` along the frozen process between the
start node and every reached node at time `≤ s_{k₀} + T` whose earlier states lie in `Gd`, from the
one-step regularity of `F` on the guard and its drift and gradient bounds on the guard inside `Gd`,
with the factor `P(A)`. -/
private theorem envelope_label {Θ : Type*} [MeasurableSpace Θ] (P : ∀ k, Measure (Ωs k))
    [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ)
    (G : Θ → ℕ → Set (ι → ℝ)) (hG : ∀ k, MeasurableSet {p : Θ × (ι → ℝ) | p.2 ∈ G p.1 k})
    (Gd : Θ → ℕ → Set (ι → ℝ))
    {x : ℝ} (hx : 1 ≤ x) {k₀ : ℕ} (hk₀ : k₀ ≤ n) (θ : GridSpace ι n Ωs → Θ)
    (hθ : Measurable[gridPast k₀] θ) (z₀ : GridSpace ι n Ωs → ι → ℝ)
    (hz₀ : Measurable[gridPast k₀] z₀) (F : Θ → ℕ → (ι → ℝ) → ℝ)
    (hFm : ∀ k, Measurable fun p : Θ × (ι → ℝ) => F p.1 k p.2) {K δ Dr Ed Bg r rA σ η T : ℝ}
    (hK : 0 ≤ K) (hδ : g.mesh ≤ δ) (hδ1 : δ ≤ 1 / 2) (hEd : 0 ≤ Ed) (hBg : 0 ≤ Bg)
    (hDr : 0 ≤ Dr) (hr : 0 < r) (hrA : 0 < rA) (hσ : 0 < σ) (hη : 0 < η) (hT : 0 ≤ T)
    (hσ2 : 6 * Bg * T + 2 * Fintype.card ι * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤ σ ^ 2)
    (Aev : Set (GridSpace ι n Ωs)) (hAev : MeasurableSet[gridPast k₀] Aev)
    (h3 : ∀ ω k, ∀ Z ∈ G (θ ω) k, ∀ Z' ∈ Metric.closedBall Z (Real.sqrt (g.stepVarN γ k) * x),
      ContDiffAt ℝ 3 (F (θ ω) (k + 1)) Z' ∧
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (F (θ ω) (k + 1)) Z'‖ ≤ K)
    (hdrift : ∀ ω k, ∀ Z ∈ G (θ ω) k, Z ∈ Gd (θ ω) k →
      |F (θ ω) (k + 1) Z - F (θ ω) k Z +
          g.stepVarN γ k / 2 * laplacianAt (F (θ ω) (k + 1)) Z| ≤
        (gridTime g (k + 1) - gridTime g k) * Dr + Ed * (gridTime g (k + 1) - gridTime g k) ^ 2)
    (hgrad : ∀ ω k, ∀ Z ∈ G (θ ω) (k + 1), Z ∈ Gd (θ ω) (k + 1) →
      ∑ y, (fderiv ℝ (F (θ ω) (k + 1)) Z (Pi.single y 1)) ^ 2 ≤
        Bg / remVar γ (gridTime g (k + 1))) :
    ∃ S : Set (GridSpace ι n Ωs),
      (gridMeasure P).real (Aev ∩ S) ≤ (2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) +
          2 * Real.exp (-rA ^ 2 / (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2)))) *
        (gridMeasure P).real Aev ∧
      ∀ ω ∉ S, ∀ j : ℕ, k₀ + j ≤ n → gridTime g (k₀ + j) ≤ gridTime g k₀ + T →
        (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).1 = true →
        (∀ m < j, (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ Gd (θ ω) (k₀ + m)) →
        |F (θ ω) (k₀ + j) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2 -
          F (θ ω) k₀ (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω 0).2| ≤
        r + Real.sqrt (γ * δ) * K * x + 2 * rA + Dr * T +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := by
  refine ⟨{ω | ∃ j : ℕ, k₀ + j ≤ n ∧ gridTime g (k₀ + j) ≤ gridTime g k₀ + T ∧
      (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).1 = true ∧
      (∀ m < j, (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ Gd (θ ω) (k₀ + m)) ∧
      r + Real.sqrt (γ * δ) * K * x + 2 * rA + Dr * T +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) <
        |F (θ ω) (k₀ + j) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2 -
          F (θ ω) k₀ (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω 0).2|}, ?_,
    fun ω hω j h1 h2 h3 h4 => not_lt.1 fun h => hω ⟨j, h1, h2, h3, h4, h⟩⟩
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := ι) P with hμdef
  have hx0 : 0 ≤ x := by linarith
  have hδ0 : 0 ≤ δ := (envelope_step_le_mesh g n).trans hδ |>.trans' (by
    rw [sub_nonneg]; exact envelope_time_mono g (Nat.le_succ n))
  set d := Fintype.card ι with hd
  have hv : ∀ k, 0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ γ * δ := fun k => by
    obtain ⟨h1, h2⟩ := envelope_stepVar_le g hγ.le k
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ((envelope_step_le_mesh g k).trans hδ) hγ.le)⟩
  have hΔ : ∀ k, 0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ δ :=
    fun k => ⟨sub_nonneg.2 (envelope_time_mono g (Nat.le_succ k)),
      (envelope_step_le_mesh g k).trans hδ⟩
  -- the open sets where `F_k(t, ·)` is `C³`
  set U : Θ → ℕ → Set (ι → ℝ) := fun t k => {Z | ContDiffAt ℝ 3 (F t k) Z} with hUdef
  have hU : ∀ t k, IsOpen (U t k) := fun t k => isOpen_iff_mem_nhds.2 fun Z hZ =>
    (show ContDiffAt ℝ 3 (F t k) Z from hZ).eventually (by decide)
  have hF3 : ∀ t k, ContDiffOn ℝ 3 (F t k) (U t k) := fun t k Z hZ =>
    (show ContDiffAt ℝ 3 (F t k) Z from hZ).contDiffWithinAt
  have hball : ∀ ω m, ∀ z ∈ G (θ ω) (k₀ + m),
      Metric.closedBall z (Real.sqrt (g.stepVarN γ (k₀ + m)) * x) ⊆ U (θ ω) (k₀ + m + 1) :=
    fun ω m z hz z' hz' => (h3 ω _ z hz z' hz').1
  have hK1 : ∀ ω m, ∀ z ∈ G (θ ω) (k₀ + m), ‖fderiv ℝ (F (θ ω) (k₀ + m + 1)) z‖ ≤ K :=
    fun ω m z hz => by
      have := (h3 ω _ z hz z (Metric.mem_closedBall_self
        (mul_nonneg (Real.sqrt_nonneg _) hx0))).2 1 (by simp)
      rwa [norm_iteratedFDeriv_one] at this
  -- the process, its active events and the draws
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℕ → GridSpace ι n Ωs → ι → ℝ,
      Zs = fun m ω => (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 := ⟨_, rfl⟩
  have hZm : ∀ m, Measurable[gridPast (k₀ + m)] (Zs m) := fun m => by
    rw [hZs]; exact (envelope_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).1
  have hAm : ∀ m, MeasurableSet[gridPast (k₀ + m)]
      {ω | frozenActive g γ (G (θ ω)) x k₀ z₀ m ω} :=
    fun m => (envelope_adapted g γ G hG x k₀ θ hθ z₀ hz₀ m).2
  have hθm : ∀ m, Measurable[gridPast (k₀ + m)] θ := fun m =>
    hθ.mono (gridPast_mono (Nat.le_add_right k₀ m)) le_rfl
  have hactG : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → Zs m ω ∈ G (θ ω) (k₀ + m) :=
    fun m ω h => by rw [hZs]; exact h.2
  -- the gradient coefficient, its truncation, and the linear parts
  obtain ⟨A, hA⟩ : ∃ A : ℕ → GridSpace ι n Ωs → ι → ℝ, A = fun m ω y =>
      if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω) (Pi.single y 1)
      else 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, B = fun m => 2 * Bg / remVar γ (gridTime g (k₀ + m + 1)) +
      2 * d * K ^ 2 * g.stepVarN γ (k₀ + m) * x ^ 2 := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℕ → GridSpace ι n Ωs → ι → ℝ, A' = fun m ω y =>
      if ∑ y', A m ω y' ^ 2 ≤ B m then A m ω y else 0 := ⟨_, rfl⟩
  obtain ⟨Lin, hLin⟩ : ∃ Lin : ℕ → GridSpace ι n Ωs → ℝ, Lin = fun m ω =>
      boxInd x (drawAt ω (k₀ + m)) * Real.sqrt (g.stepVarN γ (k₀ + m)) *
        ∑ y, A m ω y * drawAt ω (k₀ + m) y := ⟨_, rfl⟩
  obtain ⟨Lin', hLin'⟩ : ∃ Lin' : ℕ → GridSpace ι n Ωs → ℝ, Lin' = fun m ω =>
      boxInd x (drawAt ω (k₀ + m)) * Real.sqrt (g.stepVarN γ (k₀ + m)) *
        ∑ y, A' m ω y * drawAt ω (k₀ + m) y := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → GridSpace ι n Ωs → ℝ, D = fun m ω =>
      F (θ ω) (k₀ + m + 1) (Zs (m + 1) ω) - F (θ ω) (k₀ + m + 1) (Zs m ω) := ⟨_, rfl⟩
  have hAmeas : ∀ m, Measurable[gridPast (k₀ + m)] (A m) := fun m => by
    choose Φ hΦm hΦ using fun y => envelope_fderiv_meas (fun t => F t (k₀ + m + 1)) (hFm _) y
    have e : A m = fun ω y => if frozenActive g γ (G (θ ω)) x k₀ z₀ m ω then
        Φ y (θ ω, Zs m ω) else 0 := by
      rw [hA]
      funext ω y
      by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω
      · simp only [hact, ite_true]
        refine (hΦ y (θ ω) (Zs m ω) ?_).symm
        exact (h3 ω _ _ (hactG m ω hact) _ (Metric.mem_closedBall_self
          (mul_nonneg (Real.sqrt_nonneg _) hx0))).1.differentiableAt (by norm_num)
      · simp only [hact, ite_false]
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m)
    rw [e]
    exact Measurable.of_eval fun y => Measurable.ite (hAm m)
      ((hΦm y).comp ((hθm m).prodMk (hZm m))) measurable_const
  have hA'meas : ∀ m, Measurable[gridPast (k₀ + m)] (A' m) := fun m => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m)
    have hs : MeasurableSet {ω : GridSpace ι n Ωs | ∑ y', A m ω y' ^ 2 ≤ B m} :=
      measurableSet_le (Finset.measurable_sum _ fun y _ =>
        ((measurable_pi_apply y).comp (hAmeas m)).pow_const 2) measurable_const
    rw [hA']
    exact Measurable.of_eval fun y => Measurable.ite hs
      ((measurable_pi_apply y).comp (hAmeas m)) measurable_const
  have hpast : ∀ m, gridPast (ι := ι) (n := n) (Ωs := Ωs) (k₀ + m) ≤ gridPast (k₀ + m + 1) :=
    fun m => gridPast_mono (Nat.le_succ _)
  have hLinmeas : ∀ m, Measurable[gridPast (k₀ + m + 1)] (Lin m) := fun m => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m + 1)
    have hdr : Measurable fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + m) := envelope_drawAt_meas _
    rw [hLin]
    exact (((envelope_boxInd_meas x).comp hdr).mul_const _).mul (Finset.measurable_sum _ fun y _ =>
      ((measurable_pi_apply y).comp ((hAmeas m).mono (hpast m) le_rfl)).mul
        ((measurable_pi_apply y).comp hdr))
  have hDmeas : ∀ m, Measurable[gridPast (k₀ + m + 1)] (D m) := fun m => by
    rw [hD]
    exact (envelope_meas2 (F := fun t Z => F t (k₀ + m + 1) Z) (hFm _) (hθm (m + 1)) (hZm (m + 1))).sub
      (envelope_meas2 (F := fun t Z => F t (k₀ + m + 1) Z) (hFm _) (hθm (m + 1))
        ((hZm m).mono (hpast m) le_rfl))
  -- one step of the process
  have hmove : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
      (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      Zs (m + 1) ω = Zs m ω + Real.sqrt (g.stepVarN γ (k₀ + m)) • drawAt ω (k₀ + m) :=
    fun m ω h1 h2 => by rw [hZs]; simp only [envelope_move g γ (G (θ ω)) x k₀ z₀ ω m h1 h2]
  have hstay : ∀ m ω, ¬(frozenActive g γ (G (θ ω)) x k₀ z₀ m ω ∧
      ∀ y, |drawAt ω (k₀ + m) y| ≤ x) → Zs (m + 1) ω = Zs m ω :=
    fun m ω h => by rw [hZs]; simp only [envelope_stay g γ (G (θ ω)) x k₀ z₀ ω m h]
  -- the linear parts are at most `√v K x`
  have hLinle : ∀ m ω, |Lin m ω| ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x := fun m ω => by
    have h0 : 0 ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
    rw [hLin]
    simp only [boxInd]
    split_ifs with hb
    · by_cases hact : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω
      · simp only [hA, hact, ite_true]
        rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact (envelope_clm_box _ hx0 hb).trans
          (mul_le_mul_of_nonneg_right (hK1 ω m _ (hactG m ω hact)) hx0)
      · simp only [hA, hact, ite_false, zero_mul, Finset.sum_const_zero, mul_zero, abs_zero]
        exact h0
    · rw [zero_mul, zero_mul, abs_zero]
      exact h0
  have hLin'le : ∀ m ω, |Lin m ω - Lin' m ω| ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * K * x :=
    fun m ω => by
      by_cases hb : ∑ y', A m ω y' ^ 2 ≤ B m
      · have e : Lin' m ω = Lin m ω := by
          rw [hLin', hLin]
          simp only [hA', hb, ite_true]
        rw [e, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
      · have e : Lin' m ω = 0 := by
          rw [hLin']
          simp only [hA', hb, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]
        rw [e, sub_zero]
        exact hLinle m ω
  -- the nonlinear part `X = D − Lin` is at most `K v x²/2`
  have hXle : ∀ m ω, |D m ω - Lin m ω| ≤ K * g.stepVarN γ (k₀ + m) * x ^ 2 / 2 := fun m ω => by
    have h0 : 0 ≤ K * g.stepVarN γ (k₀ + m) * x ^ 2 / 2 := by
      have := (hv (k₀ + m)).1
      positivity
    by_cases hab : frozenActive g γ (G (θ ω)) x k₀ z₀ m ω ∧ ∀ y, |drawAt ω (k₀ + m) y| ≤ x
    · have hp := resp_step_pathwise g hγ.le (G (θ ω)) hx0 k₀ z₀ (F (θ ω)) (U (θ ω)) (hU (θ ω))
        (fun k => (hF3 (θ ω) k).of_le (by norm_num)) m (hball ω m)
        (fun z hz z' hz' => (h3 ω _ z hz z' hz').2 2 (by simp)) ω hab.1 hab.2
      have eL : Lin m ω = Real.sqrt (g.stepVarN γ (k₀ + m)) *
          fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω) (drawAt ω (k₀ + m)) := by
        rw [hLin]
        simp only [hA, hab.1, ite_true, boxInd, hab.2, implies_true, ite_true, one_mul]
        rw [envelope_clm_apply (fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs m ω))]
      rw [hD, eL]
      simp only [hZs] at hp ⊢
      exact hp
    · rw [hD]
      simp only
      rw [hstay m ω hab, sub_self, zero_sub, abs_neg]
      have e : Lin m ω = 0 := by
        rw [hLin]
        by_cases hb : ∀ y, |drawAt ω (k₀ + m) y| ≤ x
        · have hact : ¬frozenActive g γ (G (θ ω)) x k₀ z₀ m ω := fun h => hab ⟨h, hb⟩
          simp only [hA, hact, ite_false, zero_mul, Finset.sum_const_zero, mul_zero]
        · simp only [boxInd, hb, ite_false, zero_mul]
      rw [e, abs_zero]
      exact h0
  -- integrability
  have hXint : ∀ m, Integrable (fun ω => D m ω - Lin m ω) μ := fun m =>
    Integrable.of_bound ((((hDmeas m).sub (hLinmeas m)).mono (gridPast_le _)
      le_rfl).aestronglyMeasurable) _
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hXle m ω))
  have hLinint : ∀ m, Integrable (Lin m) μ := fun m =>
    Integrable.of_bound (((hLinmeas m).mono (gridPast_le _) le_rfl).aestronglyMeasurable) _
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hLinle m ω))
  have hDint : ∀ m, Integrable (D m) μ := fun m =>
    ((hXint m).add (hLinint m)).congr (ae_of_all _ fun ω => by simp)
  -- the clipped conditional mean of the nonlinear part
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun m => K * g.stepVarN γ (k₀ + m) * x ^ 2 / 2 := ⟨_, rfl⟩
  have hb0 : ∀ m, 0 ≤ b m := fun m => by
    rw [hb]; have := (hv (k₀ + m)).1; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℕ → GridSpace ι n Ωs → ℝ, c = fun m ω =>
      max (-b m) (min (b m) (μ[fun ω => D m ω - Lin m ω | gridPast (k₀ + m)] ω)) := ⟨_, rfl⟩
  have hcmeas : ∀ m, Measurable[gridPast (k₀ + m)] (c m) := fun m => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + m)
    rw [hc]
    exact measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hcle : ∀ m ω, |c m ω| ≤ b m := fun m ω => by
    rw [hc, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [hb0 m]) (min_le_left _ _)⟩
  have hcint : ∀ m, Integrable (c m) μ := fun m =>
    Integrable.of_bound (((hcmeas m).mono (gridPast_le _) le_rfl).aestronglyMeasurable) _
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hcle m ω))
  have hclip : ∀ m, c m =ᵐ[μ] μ[fun ω => D m ω - Lin m ω | gridPast (k₀ + m)] := fun m => by
    have h := ae_bdd_abs_condExp_of_ae_bdd_abs (m := gridPast (k₀ + m)) (μ := μ)
      (ae_of_all μ fun ω => (show |D m ω - Lin m ω| ≤ b m by rw [hb]; exact hXle m ω))
    filter_upwards [h] with ω hω
    rw [hc]
    have h1 := abs_le.1 hω
    simp only
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have hAbd : ∀ m ω y, |A m ω y| ≤ K := fun m ω y => by
    rw [hA]
    simp only
    split_ifs with hact
    · exact (envelope_clm_coord _ y).trans (hK1 ω m _ (hactG m ω hact))
    · rw [abs_zero]; exact hK
  have hLin0 : ∀ m, μ[Lin m | gridPast (k₀ + m)] =ᵐ[μ] 0 := fun m => by
    have h := envelope_lin_condExp P (k₀ + m) x (Real.sqrt (g.stepVarN γ (k₀ + m))) K (A m)
      (hAmeas m) (hAbd m)
    rw [hLin]
    exact h
  have hXD : ∀ m, μ[fun ω => D m ω - Lin m ω | gridPast (k₀ + m)] =ᵐ[μ]
      μ[D m | gridPast (k₀ + m)] - μ[Lin m | gridPast (k₀ + m)] := fun m =>
    condExp_sub (hDint m) (hLinint m) _
  have hcond : ∀ m, ∀ᵐ ω ∂μ, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
      |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
        laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤ K * taylorErr d (g.stepVarN γ (k₀ + m)) x :=
    fun m => by
      have h := envelope_condMean P g hγ G hG hx hK k₀ θ hθ z₀ hz₀ F hFm U hU hF3 m
        (fun ω => hball ω m) (fun ω z hz z' hz' => (h3 ω _ z hz z' hz').2)
      have e : (fun ω' => F (θ ω') (k₀ + m + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' (m + 1)).2 -
          F (θ ω') (k₀ + m + 1) (frozenSeq g γ (G (θ ω')) x k₀ z₀ ω' m).2) = D m := by
        rw [hD, hZs]
      rw [e] at h
      rw [hZs]
      exact h
  have hAE : ∀ᵐ ω ∂μ, ∀ m, c m ω = μ[D m | gridPast (k₀ + m)] ω ∧
      (frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
        |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
          laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤
            K * taylorErr d (g.stepVarN γ (k₀ + m)) x) := by
    refine ae_all_iff.2 fun m => ?_
    filter_upwards [hclip m, hXD m, hLin0 m, hcond m] with ω h1 h2 h3 h4
    refine ⟨?_, h4⟩
    rw [h1, h2, Pi.sub_apply, h3, Pi.zero_apply, sub_zero]
  -- the Azuma martingale of the nonlinear parts
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → GridSpace ι n Ωs → ℝ,
      Y = fun j ω => ∑ t ∈ Finset.range j, ((D t ω - Lin t ω) - c t ω) := ⟨_, rfl⟩
  have hYsucc : ∀ j ω, Y (j + 1) ω - Y j ω = (D j ω - Lin j ω) - c j ω := fun j ω => by
    rw [hY]; simp only [Finset.sum_range_succ, add_sub_cancel_left]
  have hYmeas : ∀ j, Measurable[gridPast (k₀ + j)] (Y j) := fun j => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + j)
    rw [hY]
    refine Finset.measurable_sum _ fun t ht => ?_
    have htj : k₀ + t + 1 ≤ k₀ + j := by have := Finset.mem_range.1 ht; omega
    exact (((hDmeas t).sub (hLinmeas t)).mono (gridPast_mono htj) le_rfl).sub
      ((hcmeas t).mono (gridPast_mono (by omega)) le_rfl)
  obtain ⟨cA, hcA⟩ : ∃ cA : ℕ → ℝ,
      cA = fun t => K * g.stepVarN γ (k₀ + t) * x ^ 2 + (if t = 0 then η else 0) := ⟨_, rfl⟩
  have hinc : ∀ j ω, |Y (j + 1) ω - Y j ω| ≤ cA j := fun j ω => by
    rw [hYsucc]
    have h1 := hXle j ω
    have h2 := hcle j ω
    have h3 : |(D j ω - Lin j ω) - c j ω| ≤ K * g.stepVarN γ (k₀ + j) * x ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [hb] at h2
      linarith
    rw [hcA]
    simp only
    split_ifs <;> linarith
  have hmart : ∀ j, μ[fun ω => Y (j + 1) ω - Y j ω | gridPast (k₀ + j)] =ᵐ[μ] 0 := fun j => by
    have e : (fun ω => Y (j + 1) ω - Y j ω) = (fun ω => D j ω - Lin j ω) - c j :=
      funext fun ω => by rw [hYsucc]; rfl
    rw [e]
    refine (condExp_sub (hXint j) (hcint j) _).trans ?_
    rw [condExp_of_stronglyMeasurable (gridPast_le _) (hcmeas j).stronglyMeasurable (hcint j)]
    filter_upwards [hclip j] with ω h
    rw [Pi.sub_apply, h, sub_self, Pi.zero_apply]
  have hazuma := grid_condAzuma ι n Ωs P k₀ (n + 1) Y cA Aev hYmeas
    (fun ω => by rw [hY]; simp) hinc hmart hAev rA hrA
  -- the bracket of the nonlinear increments
  have hsumv : ∀ N : ℕ, ∑ t ∈ Finset.range N, g.stepVarN γ (k₀ + t) ≤ γ := fun N => by
    have := envelope_sum_stepVar g hγ.le (Nat.le_add_right k₀ N)
    rwa [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at this
  have hSc : ∑ t ∈ Finset.range (n + 1), cA t ^ 2 ≤
      2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2 := by
    have hterm : ∀ t ∈ Finset.range (n + 1), cA t ^ 2 ≤
        2 * K ^ 2 * x ^ 4 * (γ * δ) * g.stepVarN γ (k₀ + t) + 2 * (if t = 0 then η ^ 2 else 0) :=
      fun t _ => by
        rw [hcA]
        simp only
        have hv1 := hv (k₀ + t)
        have hsq : g.stepVarN γ (k₀ + t) ^ 2 ≤ (γ * δ) * g.stepVarN γ (k₀ + t) := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hv1.2 hv1.1
        have hK2 : 0 ≤ K ^ 2 * x ^ 4 := by positivity
        split_ifs
        · nlinarith [sq_nonneg (K * g.stepVarN γ (k₀ + t) * x ^ 2 - η),
            mul_le_mul_of_nonneg_left hsq hK2]
        · nlinarith [mul_le_mul_of_nonneg_left hsq hK2]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.zero_lt_succ, ite_true]
    have := mul_le_mul_of_nonneg_left (hsumv (n + 1))
      (show 0 ≤ 2 * K ^ 2 * x ^ 4 * (γ * δ) by positivity)
    nlinarith
  have hScpos : 0 < ∑ t ∈ Finset.range (n + 1), cA t ^ 2 := by
    have h0 : cA 0 ^ 2 ≤ ∑ t ∈ Finset.range (n + 1), cA t ^ 2 :=
      Finset.single_le_sum (f := fun t => cA t ^ 2) (fun t _ => sq_nonneg _)
        (Finset.mem_range.2 (Nat.zero_lt_succ n))
    have h1 : 0 < cA 0 := by
      rw [hcA]; simp only [ite_true]
      have := (hv k₀).1
      have : 0 ≤ K * g.stepVarN γ (k₀ + 0) * x ^ 2 := by
        have := (hv (k₀ + 0)).1; positivity
      linarith
    nlinarith
  -- the linear part on node blocks
  have hB0 : ∀ m, 0 ≤ B m := fun m => by
    rw [hB]
    have h1 : 0 < remVar γ (gridTime g (k₀ + m + 1)) := mul_pos hγ (Real.exp_pos _)
    have h2 := (hv (k₀ + m)).1
    positivity
  have hA'le : ∀ m ω, ∑ y, A' m ω y ^ 2 ≤ B m := fun m ω => by
    rw [hA']
    simp only
    split_ifs with hb
    · exact hb
    · simp [hB0 m]
  -- the prefix: from the start node to the last node at time `≤ s_{k₀} + T`
  obtain ⟨uN, huN⟩ : ∃ uN : ℕ,
      uN = Nat.findGreatest (fun k => gridTime g k ≤ gridTime g k₀ + T) n := ⟨_, rfl⟩
  have hkuN : k₀ ≤ uN := by
    rw [huN]; exact Nat.le_findGreatest hk₀ (by linarith)
  have huNn : uN ≤ n := by rw [huN]; exact Nat.findGreatest_le n
  have huNT : gridTime g uN ≤ gridTime g k₀ + T := by
    rw [huN]
    exact Nat.findGreatest_spec (P := fun k => gridTime g k ≤ gridTime g k₀ + T) hk₀
      (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, u = fun t : ℕ => if t = 0 then k₀ else uN := ⟨_, rfl⟩
  have hmono : Monotone u := fun a b hab => by
    rw [hu]
    simp only
    split_ifs <;> first | exact le_rfl | exact hkuN | omega
  have hu0 : u 0 = k₀ := by rw [hu]; simp
  have hu1 : u (0 + 1) = uN := by rw [hu]; simp
  obtain ⟨a, ha⟩ : ∃ a : ℕ → GridSpace ι n Ωs → ι → ℝ,
      a = fun j ω y => if k₀ ≤ j then A' (j - k₀) ω y else 0 := ⟨_, rfl⟩
  have hameas : ∀ j y, Measurable[gridPast j] fun ω => a j ω y := fun j y => by
    rw [ha]
    by_cases h : k₀ ≤ j
    · simp only [h, ite_true]
      have hm := hA'meas (j - k₀)
      rw [Nat.add_sub_cancel' h] at hm
      exact @Measurable.comp _ _ _ (gridPast j) _ _ _ _ (measurable_pi_apply y) hm
    · simp only [h, ite_false]
      exact @measurable_const _ _ _ (gridPast j) _
  have hbracket : ∀ t < (1 : ℕ), ∀ ω, ∑ j ∈ Finset.Ico (u t) (u (t + 1)),
      g.stepVarN γ j * ∑ y, a j ω y ^ 2 ≤ σ ^ 2 := fun t ht ω => by
    obtain rfl : t = 0 := by omega
    rw [hu0, hu1]
    have hterm : ∀ j ∈ Finset.Ico k₀ uN, g.stepVarN γ j * ∑ y, a j ω y ^ 2 ≤
        2 * Bg * (3 * (gridTime g (j + 1) - gridTime g j)) +
          2 * d * K ^ 2 * x ^ 2 * (γ * δ) * g.stepVarN γ j := fun j hj => by
      have hkj : k₀ ≤ j := (Finset.mem_Ico.1 hj).1
      have e : ∑ y, a j ω y ^ 2 = ∑ y, A' (j - k₀) ω y ^ 2 := by
        rw [ha]; simp only [hkj, ite_true]
      have h1 := hA'le (j - k₀) ω
      rw [hB] at h1
      simp only [Nat.add_sub_cancel' hkj] at h1
      rw [e]
      have hvj := hv j
      have hβ : 0 < remVar γ (gridTime g (j + 1)) := mul_pos hγ (Real.exp_pos _)
      have hdiv := envelope_stepVar_div g hγ j ((hΔ j).2.trans hδ1)
      rw [div_le_iff₀ hβ] at hdiv
      have h2 : g.stepVarN γ j * (2 * Bg / remVar γ (gridTime g (j + 1))) ≤
          2 * Bg * (3 * (gridTime g (j + 1) - gridTime g j)) := by
        rw [mul_div_assoc', div_le_iff₀ hβ]
        nlinarith
      have h3 : g.stepVarN γ j * (2 * d * K ^ 2 * g.stepVarN γ j * x ^ 2) ≤
          2 * d * K ^ 2 * x ^ 2 * (γ * δ) * g.stepVarN γ j := by
        have : 0 ≤ 2 * (d : ℝ) * K ^ 2 * x ^ 2 * g.stepVarN γ j :=
          mul_nonneg (by positivity) hvj.1
        nlinarith [mul_le_mul_of_nonneg_left hvj.2 this]
      calc g.stepVarN γ j * ∑ y, A' (j - k₀) ω y ^ 2
          ≤ g.stepVarN γ j * (2 * Bg / remVar γ (gridTime g (j + 1)) +
              2 * d * K ^ 2 * g.stepVarN γ j * x ^ 2) := mul_le_mul_of_nonneg_left h1 hvj.1
        _ ≤ _ := by rw [mul_add]; exact add_le_add h2 h3
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      envelope_sum_step g hkuN]
    have h1 : gridTime g uN - gridTime g k₀ ≤ T := by linarith
    have h2 := envelope_sum_stepVar g hγ.le hkuN
    have h3 : 0 ≤ 2 * (d : ℝ) * K ^ 2 * x ^ 2 * (γ * δ) :=
      mul_nonneg (by positivity) (mul_nonneg hγ.le hδ0)
    nlinarith [mul_le_mul_of_nonneg_left h2 h3, mul_le_mul_of_nonneg_left h1 hBg]
  have hunit := grid_condUnitMax ι n Ωs P g γ x σ r 1 u a Aev hγ hσ hr.le hmono hameas hbracket
    (by rw [hu0]; exact hAev)
  -- before the last step of a path that stays in the guard, the truncation is inactive
  have hAB : ∀ m ω, frozenActive g γ (G (θ ω)) x k₀ z₀ m ω → (∀ y, |drawAt ω (k₀ + m) y| ≤ x) →
      frozenActive g γ (G (θ ω)) x k₀ z₀ (m + 1) ω → Zs (m + 1) ω ∈ Gd (θ ω) (k₀ + m + 1) →
      ∑ y, A m ω y ^ 2 ≤ B m :=
        fun m ω hact hbox hact1 hgd1 => by
    have hZG := hactG m ω hact
    have hZG1 : Zs (m + 1) ω ∈ G (θ ω) (k₀ + m + 1) := hactG (m + 1) ω hact1
    set s := Metric.closedBall (Zs m ω) (Real.sqrt (g.stepVarN γ (k₀ + m)) * x) with hs
    have hmem0 : Zs m ω ∈ s := Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _) hx0)
    have hstep : ‖Zs (m + 1) ω - Zs m ω‖ ≤ Real.sqrt (g.stepVarN γ (k₀ + m)) * x := by
      rw [hZs]; exact frozenSeq_step_le g γ (G (θ ω)) hx0 k₀ z₀ ω m
    have hmem1 : Zs (m + 1) ω ∈ s := by
      rw [hs, Metric.mem_closedBall, dist_eq_norm]; exact hstep
    have hmv := (convex_closedBall (Zs m ω) _).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ (F (θ ω) (k₀ + m + 1))) (C := K)
      (fun z hz => (((h3 ω _ _ hZG z hz).1).fderiv_right (m := 2) (by norm_num)).differentiableAt
        (by norm_num))
      (fun z hz => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (h3 ω _ _ hZG z hz).2 2 (by simp)) hmem1 hmem0
    have hcoord : ∀ y, |A m ω y - fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1)| ≤
        K * (Real.sqrt (g.stepVarN γ (k₀ + m)) * x) := fun y => by
      rw [hA]
      simp only [hact, ite_true]
      rw [← sub_apply]
      refine (envelope_clm_coord _ y).trans (hmv.trans ?_)
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hstep hK
    have hg := hgrad ω (k₀ + m) (Zs (m + 1) ω) hZG1 hgd1
    rw [hB]
    have hterm : ∀ y, A m ω y ^ 2 ≤
        2 * (fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1)) ^ 2 +
          2 * (K ^ 2 * g.stepVarN γ (k₀ + m) * x ^ 2) := fun y => by
      have h1 := hcoord y
      have h2 : (K * (Real.sqrt (g.stepVarN γ (k₀ + m)) * x)) ^ 2 =
          K ^ 2 * g.stepVarN γ (k₀ + m) * x ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hv _).1]; ring
      have h3' := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      rw [h2] at h3'
      nlinarith [sq_nonneg (A m ω y -
        2 * fderiv ℝ (F (θ ω) (k₀ + m + 1)) (Zs (m + 1) ω) (Pi.single y 1))]
    refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hβ : 0 < remVar γ (gridTime g (k₀ + m + 1)) := mul_pos hγ (Real.exp_pos _)
    simp only
    rw [← hd, mul_div_assoc]
    nlinarith [hg]
  -- the deterministic bound on the good event
  have hsub : Aev ∩ {ω | ∃ j : ℕ, k₀ + j ≤ n ∧ gridTime g (k₀ + j) ≤ gridTime g k₀ + T ∧
      (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).1 = true ∧
      (∀ m < j, (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 ∈ Gd (θ ω) (k₀ + m)) ∧
      r + Real.sqrt (γ * δ) * K * x + 2 * rA + Dr * T +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) <
        |F (θ ω) (k₀ + j) (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω j).2 -
          F (θ ω) k₀ (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω 0).2|} ⊆
      (Aev ∩ {ω | ∃ t < (1 : ℕ), ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
        r ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, a j ω y * drawAt ω j y|} ∪ Aev ∩ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|}) ∪
      {ω | ¬ ∀ m, c m ω = μ[D m | gridPast (k₀ + m)] ω ∧
        (frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
          |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
            laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤
              K * taylorErr d (g.stepVarN γ (k₀ + m)) x)} := by
    rintro ω ⟨hωA, hω⟩
    obtain ⟨j, hjn, hjT, halive, hgd, hlt⟩ := hω
    by_cases h1 : ∃ t < (1 : ℕ), ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
        r ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, a j ω y * drawAt ω j y|
    · exact Or.inl (Or.inl ⟨hωA, h1⟩)
    by_cases h2 : ∃ j ≤ n + 1, rA ≤ |Y j ω|
    · exact Or.inl (Or.inr ⟨hωA, h2⟩)
    by_cases h3e : ∀ m, c m ω = μ[D m | gridPast (k₀ + m)] ω ∧
        (frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
          |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
            laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤
              K * taylorErr d (g.stepVarN γ (k₀ + m)) x)
    swap
    · exact Or.inr h3e
    exfalso
    have hL : ∀ k, k₀ ≤ k → k ≤ uN →
        |∑ j ∈ Finset.Ico k₀ k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, a j ω y * drawAt ω j y| < r := fun k hk1 hk2 => not_le.1 fun h =>
        h1 ⟨0, Nat.zero_lt_one, k, by rw [hu0]; exact hk1, by rw [hu1]; exact hk2,
          by rw [hu0]; exact h⟩
    have hYb : ∀ j' ≤ n + 1, |Y j' ω| < rA := fun j' hj' => not_le.1 fun h => h2 ⟨j', hj', h⟩
    have hpath := envelope_alive g γ (G (θ ω)) x k₀ z₀ ω j halive
    have hZj : ∀ m, (frozenSeq g γ (G (θ ω)) x k₀ z₀ ω m).2 = Zs m ω := fun m => by rw [hZs]
    rw [hZj, hZj] at hlt
    simp only [hZj] at hgd
    have hjuN : k₀ + j ≤ uN := by
      rw [huN]; exact Nat.le_findGreatest hjn hjT
    -- telescoping into the four parts
    have htel : F (θ ω) (k₀ + j) (Zs j ω) - F (θ ω) k₀ (Zs 0 ω) =
        (∑ m ∈ Finset.Ico 0 j, Lin' m ω) + (∑ m ∈ Finset.Ico 0 j, (Lin m ω - Lin' m ω)) +
          (∑ m ∈ Finset.Ico 0 j, (Y (m + 1) ω - Y m ω)) +
          ∑ m ∈ Finset.Ico 0 j,
            (c m ω + (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have e0 := Finset.sum_Ico_sub (fun m => F (θ ω) (k₀ + m) (Zs m ω)) (Nat.zero_le j)
      simp only [Nat.add_zero] at e0
      rw [← e0]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hYsucc, hD]
      simp only [← add_assoc]
      ring
    -- the linear part on the prefix
    obtain ⟨L, hLdef⟩ : ∃ L : ℕ → ℝ, L = fun k => boxInd x (drawAt ω k) *
        Real.sqrt (g.stepVarN γ k) * ∑ y, a k ω y * drawAt ω k y := ⟨_, rfl⟩
    have hS1 : |∑ m ∈ Finset.Ico 0 j, Lin' m ω| ≤ r := by
      have e : ∑ m ∈ Finset.Ico 0 j, Lin' m ω = ∑ k ∈ Finset.Ico (k₀ + 0) (k₀ + j), L k := by
        rw [add_comm k₀ 0, add_comm k₀ j, ← Finset.sum_Ico_add L 0 j k₀]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hLdef, hLin', ha]
        simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
      rw [e, Nat.add_zero]
      have := hL (k₀ + j) (Nat.le_add_right k₀ j) hjuN
      rw [hLdef]
      exact this.le
    -- the truncation acts only at the last step
    have hS2 : |∑ m ∈ Finset.Ico 0 j, (Lin m ω - Lin' m ω)| ≤ Real.sqrt (γ * δ) * K * x := by
      have h0 : 0 ≤ Real.sqrt (γ * δ) * K * x :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) hx0
      rcases Nat.eq_zero_or_pos j with hij' | hij'
      · rw [hij', Finset.Ico_self, Finset.sum_empty, abs_zero]
        exact h0
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hz : ∑ m ∈ Finset.Ico 0 j', (Lin m ω - Lin' m ω) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm' := Finset.mem_Ico.1 hm
        have hpm := hpath m (by omega)
        have hpm1 := hpath (m + 1) (by omega)
        have hb := hAB m ω hpm.1 hpm.2 hpm1.1 (hgd (m + 1) (by omega))
        rw [hLin', hLin]
        simp only [hA', hb, ite_true, sub_self]
      rw [hz, zero_add]
      refine (hLin'le j' ω).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK) hx0
      exact Real.sqrt_le_sqrt (hv _).2
    -- the martingale part
    have hS3 : |∑ m ∈ Finset.Ico 0 j, (Y (m + 1) ω - Y m ω)| < 2 * rA := by
      rw [Finset.sum_Ico_sub (fun m => Y m ω) (Nat.zero_le j)]
      have := hYb j (by omega)
      have := hYb 0 (by omega)
      refine (abs_sub _ _).trans_lt ?_
      linarith
    -- the drift part
    have hS4 : |∑ m ∈ Finset.Ico 0 j,
        (c m ω + (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω)))| ≤
        Dr * T +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := by
      have hterm : ∀ m ∈ Finset.Ico 0 j,
          |c m ω + (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω))| ≤
            (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) * Dr +
              (K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + m)) x +
                Ed * (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) ^ 2) := fun m hm => by
        have hpm := hpath m (Finset.mem_Ico.1 hm).2
        obtain ⟨hc1, hc2⟩ := h3e m
        have hdr := hdrift ω (k₀ + m) (Zs m ω) (hactG m ω hpm.1) (hgd m (Finset.mem_Ico.1 hm).2)
        have hcm := hc2 hpm.1
        rw [← hc1] at hcm
        have e : c m ω + (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω)) =
            (c m ω - g.stepVarN γ (k₀ + m) / 2 * laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)) +
              (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω) +
                g.stepVarN γ (k₀ + m) / 2 * laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        linarith
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have e1 : ∑ m ∈ Finset.Ico 0 j, (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) =
          gridTime g (k₀ + j) - gridTime g k₀ := by
        have := Finset.sum_Ico_sub (fun m => gridTime g (k₀ + m)) (Nat.zero_le j)
        simp only [Nat.add_zero] at this
        exact this
      have e2 : ∑ m ∈ Finset.Ico 0 j, (K * taylorErr (Fintype.card ι) (g.stepVarN γ (k₀ + m)) x +
            Ed * (gridTime g (k₀ + m + 1) - gridTime g (k₀ + m)) ^ 2) =
          ∑ k ∈ Finset.Ico (k₀ + 0) (k₀ + j),
            (K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
              Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := by
        rw [add_comm k₀ 0, add_comm k₀ j, ← Finset.sum_Ico_add (fun k =>
          K * taylorErr (Fintype.card ι) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) 0 j k₀]
      rw [e1, mul_comm, e2]
      have hDrT : Dr * (gridTime g (k₀ + j) - gridTime g k₀) ≤ Dr * T :=
        mul_le_mul_of_nonneg_left (by linarith) hDr
      refine add_le_add hDrT (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_)
      · intro k hk
        have := Finset.mem_Ico.1 hk
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      · have hte : 0 ≤ taylorErr (Fintype.card ι) (g.stepVarN γ k) x := by
          unfold taylorErr gaussTail
          have h1 := Real.rpow_nonneg (hv k).1 (3 / 2)
          have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _) (3 / 2)
          have h3 := (hv k).1
          positivity
        exact add_nonneg (mul_nonneg hK hte) (mul_nonneg hEd (sq_nonneg _))
    rw [htel] at hlt
    have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hS1 hS2)) hS3.le)) hS4)
    have hlt2 := hlt.trans_le this
    have h3' := hS3
    linarith [(abs_add_le ((∑ m ∈ Finset.Ico 0 j, Lin' m ω) +
          (∑ m ∈ Finset.Ico 0 j, (Lin m ω - Lin' m ω)) +
          ∑ m ∈ Finset.Ico 0 j, (Y (m + 1) ω - Y m ω))
          (∑ m ∈ Finset.Ico 0 j,
            (c m ω + (F (θ ω) (k₀ + m + 1) (Zs m ω) - F (θ ω) (k₀ + m) (Zs m ω))))),
      (abs_add_le ((∑ m ∈ Finset.Ico 0 j, Lin' m ω) +
          ∑ m ∈ Finset.Ico 0 j, (Lin m ω - Lin' m ω))
          (∑ m ∈ Finset.Ico 0 j, (Y (m + 1) ω - Y m ω))),
      (abs_add_le (∑ m ∈ Finset.Ico 0 j, Lin' m ω) (∑ m ∈ Finset.Ico 0 j, (Lin m ω - Lin' m ω)))]
  -- the measure of the bad events
  have hAbad : μ.real (Aev ∩ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|}) ≤ 2 * Real.exp (-rA ^ 2 /
      (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2))) * μ.real Aev := by
    refine hazuma.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hN : μ.real {ω | ¬ ∀ m, c m ω = μ[D m | gridPast (k₀ + m)] ω ∧
      (frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
        |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
          laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤
            K * taylorErr d (g.stepVarN γ (k₀ + m)) x)} = 0 := by
    rw [measureReal_def, ae_iff.1 hAE]
    rfl
  calc μ.real _ ≤ μ.real ((Aev ∩ {ω | ∃ t < (1 : ℕ), ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
        r ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, a j ω y * drawAt ω j y|} ∪ Aev ∩ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|}) ∪
        {ω | ¬ ∀ m, c m ω = μ[D m | gridPast (k₀ + m)] ω ∧
          (frozenActive g γ (G (θ ω)) x k₀ z₀ m ω →
            |μ[D m | gridPast (k₀ + m)] ω - g.stepVarN γ (k₀ + m) / 2 *
              laplacianAt (F (θ ω) (k₀ + m + 1)) (Zs m ω)| ≤
                K * taylorErr d (g.stepVarN γ (k₀ + m)) x)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real (Aev ∩ {ω | ∃ t < (1 : ℕ), ∃ k, u t ≤ k ∧ k ≤ u (t + 1) ∧
          r ≤ |∑ j ∈ Finset.Ico (u t) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
            ∑ y, a j ω y * drawAt ω j y|}) +
          μ.real (Aev ∩ {ω | ∃ j ≤ n + 1, rA ≤ |Y j ω|}) + 0 := by
        rw [← hN]
        exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ _ := by
        rw [add_zero, add_mul]
        refine add_le_add (hunit.trans_eq ?_) hAbad
        push_cast
        ring

end Label

/-! ### The leftover terms -/

section Err

/-- The leftover terms of the one-label bound (last step, Taylor errors, second-order time
errors) are at most `J √γ / 4` once `N_g ≥ 4`. -/
private theorem envelope_err (g : GridNodes n) {γ x N A J : ℝ} {d k₀ : ℕ} (hN : 4 ≤ N)
    (hA : 0 ≤ A) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hd1 : 1 ≤ d) (hdN : (d : ℝ) ≤ N)
    (hγd : 1 / γ ≤ d) (hJ : 1 ≤ J) (hx : 1 ≤ x) (hxN : x ^ 2 ≤ N)
    (hcap : truncCap d n N (A + 4) ≤ x) (hmesh : g.mesh ≤ N ^ (-(2 * A + 10)))
    (hT : gridTime g n - gridTime g k₀ ≤ 1 + Real.log d) (hk₀ : k₀ ≤ n) :
    Real.sqrt (γ * N ^ (-(2 * A + 10))) * N ^ A * x +
        ∑ k ∈ Finset.Ico k₀ n, (N ^ A * taylorErr d (g.stepVarN γ k) x +
          3 * d * N ^ A * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤
      J * Real.sqrt γ / 4 := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set K := N ^ A with hKdef
  set ε := N ^ (-(A + 5)) with hεdef
  have hK1 : 1 ≤ K := Real.one_le_rpow hN1 hA
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hN0 _
  have hδ : N ^ (-(2 * A + 10)) = ε ^ 2 := by
    rw [hεdef, sq, ← Real.rpow_add hN0]
    ring_nf
  have hKε : K * ε = 1 / N ^ 5 := by
    rw [hKdef, hεdef, ← Real.rpow_add hN0, show A + -(A + 5) = -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hN0.le, Real.rpow_natCast, one_div]
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hx0 : 0 ≤ x := by linarith
  have hxN' : x ≤ N := by nlinarith
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hstep : ∀ k, 0 ≤ g.stepVarN γ k ∧ g.stepVarN γ k ≤ ε ^ 2 ∧
      0 ≤ gridTime g (k + 1) - gridTime g k ∧ gridTime g (k + 1) - gridTime g k ≤ ε ^ 2 := by
    intro k
    obtain ⟨h1, h2⟩ := envelope_stepVar_le g hγ.le k
    have h3 := (envelope_step_le_mesh g k).trans hmesh
    rw [hδ] at h3
    have h4 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
      sub_nonneg.2 (envelope_time_mono g (Nat.le_succ k))
    refine ⟨h1, ?_, h4, h3⟩
    calc g.stepVarN γ k ≤ γ * (gridTime g (k + 1) - gridTime g k) := h2
      _ ≤ 1 * ε ^ 2 := mul_le_mul hγ1 h3 h4 zero_le_one
      _ = ε ^ 2 := one_mul _
  -- the last step
  have hE1 : Real.sqrt (γ * N ^ (-(2 * A + 10))) * K * x ≤ 1 / N ^ 4 := by
    have h1 : Real.sqrt (γ * N ^ (-(2 * A + 10))) ≤ ε := by
      rw [hδ, Real.sqrt_le_left hε0.le]
      nlinarith [sq_nonneg ε]
    calc Real.sqrt (γ * N ^ (-(2 * A + 10))) * K * x ≤ ε * K * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith)) hx0
      _ = x / N ^ 5 := by rw [mul_comm ε, hKε]; ring
      _ ≤ N / N ^ 5 := div_le_div_of_nonneg_right hxN' (by positivity)
      _ = 1 / N ^ 4 := by field_simp
  -- the summed errors
  have hE2 : ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr d (g.stepVarN γ k) x +
      3 * d * K * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤ 7 / N ^ 3 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : k₀ = 0 := by omega
      subst this
      simp only [Finset.Ico_self, Finset.sum_empty]
      positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2nd : 0 < 2 * (n : ℝ) * d := by positivity
    -- the Gaussian tail at the cap
    have hgt : Real.exp (-x ^ 2 / 2) ≤ 1 / (2 * n * d) := by
      have hlog0 : 0 ≤ Real.log (2 * n * d) := Real.log_nonneg (by nlinarith)
      have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
      have ht : 0 ≤ 2 * Real.log (2 * n * d) + 2 * (A + 4 + 2) * Real.log N := by positivity
      have hx2 : 2 * Real.log (2 * n * d) + 2 * (A + 4 + 2) * Real.log N ≤ x ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcap 2
        rwa [Real.sq_sqrt ht] at h
      have h1 : -x ^ 2 / 2 ≤ -Real.log (2 * n * d) := by nlinarith
      calc Real.exp (-x ^ 2 / 2) ≤ Real.exp (-Real.log (2 * n * d)) := Real.exp_le_exp.2 h1
        _ = 1 / (2 * n * d) := by rw [Real.exp_neg, Real.exp_log h2nd, one_div]
    have hterm : ∀ k ∈ Finset.Ico k₀ n, K * taylorErr d (g.stepVarN γ k) x +
        3 * d * K * (gridTime g (k + 1) - gridTime g k) ^ 2 ≤
          (d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5) + 3 * N / (n * N ^ 5) +
            3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5 := fun k _ => by
      obtain ⟨hv0, hvε, hΔ0, hΔε⟩ := hstep k
      set v := g.stepVarN γ k
      set Δ := gridTime g (k + 1) - gridTime g k
      have hsv : Real.sqrt v ≤ ε := by
        rw [Real.sqrt_le_left hε0.le]; exact hvε
      have hv32 : v ^ (3 / 2 : ℝ) ≤ v * ε := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hv0 (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left hsv hv0
      have hd32 : (d : ℝ) ^ (3 / 2 : ℝ) ≤ (d : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hd0 (by norm_num)
      have hgT : 0 ≤ gaussTail d x := by unfold gaussTail; positivity
      have hgT2 : gaussTail d x ≤ (d : ℝ) * (3 * N) * (1 / (2 * n * d)) := by
        unfold gaussTail
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hgt
          (Real.exp_pos _).le (by positivity)
      have hc : Real.sqrt v / x + v / 2 ≤ 2 * ε := by
        have h1 : Real.sqrt v / x ≤ Real.sqrt v := div_le_self (Real.sqrt_nonneg _) hx
        nlinarith
      have hT1 : taylorErr d v x ≤ (d : ℝ) ^ 2 * (v * ε) / 2 +
          2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d))) := by
        unfold taylorErr
        have h1 : (d : ℝ) ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) ≤ (d : ℝ) ^ 2 * (v * ε) :=
          mul_le_mul hd32 hv32 (Real.rpow_nonneg hv0 _) (by positivity)
        have h2 : (Real.sqrt v / x + v / 2) * gaussTail d x ≤
            2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d))) :=
          mul_le_mul hc hgT2 hgT (by positivity)
        linarith
      have hT2 : 3 * d * K * Δ ^ 2 ≤ 3 * d * Δ / N ^ 5 := by
        have h1 : Δ ^ 2 ≤ ε ^ 2 * Δ := by rw [sq]; exact mul_le_mul_of_nonneg_right hΔε hΔ0
        have h2 : K * ε ^ 2 ≤ 1 / N ^ 5 := by
          rw [sq, ← mul_assoc, hKε]
          exact mul_le_of_le_one_right (by positivity) hε1
        calc 3 * d * K * Δ ^ 2 ≤ 3 * d * K * (ε ^ 2 * Δ) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 3 * d * Δ * (K * ε ^ 2) := by ring
          _ ≤ 3 * d * Δ * (1 / N ^ 5) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 3 * d * Δ / N ^ 5 := by ring
      have hT1' : K * taylorErr d v x ≤ (d : ℝ) ^ 2 * v / (2 * N ^ 5) + 3 * N / (n * N ^ 5) := by
        have e : K * ((d : ℝ) ^ 2 * (v * ε) / 2 + 2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d)))) =
            (K * ε) * ((d : ℝ) ^ 2 * v / 2 + 3 * N / n) := by
          field_simp
        calc K * taylorErr d v x ≤ K * ((d : ℝ) ^ 2 * (v * ε) / 2 +
              2 * ε * ((d : ℝ) * (3 * N) * (1 / (2 * n * d)))) :=
              mul_le_mul_of_nonneg_left hT1 (by linarith)
          _ = _ := by rw [e, hKε]; field_simp
      linarith
    have h1 : ∑ k ∈ Finset.Ico k₀ n, g.stepVarN γ k ≤ 1 :=
      (envelope_sum_stepVar g hγ.le hk₀).trans hγ1
    have h0 : 0 ≤ ∑ k ∈ Finset.Ico k₀ n, g.stepVarN γ k :=
      Finset.sum_nonneg fun k _ => (hstep k).1
    have h2 : (((n - k₀ : ℕ) : ℝ)) ≤ n := by exact_mod_cast Nat.sub_le n k₀
    have h3 : 1 + Real.log d ≤ d := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < d)]
    have hN5 : 0 < N ^ 5 := by positivity
    have S1 : ∑ k ∈ Finset.Ico k₀ n, (d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5) ≤
        1 / (2 * N ^ 3) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have hd2 : (d : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by linarith) hdN 2
      calc ((d : ℝ) ^ 2 * ∑ k ∈ Finset.Ico k₀ n, g.stepVarN γ k) / (2 * N ^ 5)
          ≤ N ^ 2 * 1 / (2 * N ^ 5) :=
            div_le_div_of_nonneg_right (mul_le_mul hd2 h1 h0 (by positivity)) (by positivity)
        _ = 1 / (2 * N ^ 3) := by field_simp
    have S2 : ∑ k ∈ Finset.Ico k₀ n, 3 * N / (n * N ^ 5) ≤ 1 / N ^ 3 := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      calc (((n - k₀ : ℕ) : ℝ)) * (3 * N / (n * N ^ 5)) ≤ n * (3 * N / (n * N ^ 5)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 3 / N ^ 4 := by field_simp
        _ ≤ 1 / N ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [pow_pos hN0 3]
    have S3 : ∑ k ∈ Finset.Ico k₀ n, 3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5 ≤
        3 / N ^ 3 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, envelope_sum_step g hk₀]
      have h4 : gridTime g n - gridTime g k₀ ≤ N := by linarith
      have h5 : 0 ≤ gridTime g n - gridTime g k₀ := sub_nonneg.2 (envelope_time_mono g hk₀)
      calc 3 * d * (gridTime g n - gridTime g k₀) / N ^ 5 ≤ 3 * N * N / N ^ 5 :=
            div_le_div_of_nonneg_right (mul_le_mul (by linarith) h4 h5 (by positivity))
              (by positivity)
        _ = 3 / N ^ 3 := by field_simp
    calc ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr d (g.stepVarN γ k) x +
          3 * d * K * (gridTime g (k + 1) - gridTime g k) ^ 2)
        ≤ ∑ k ∈ Finset.Ico k₀ n, ((d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5) +
            3 * N / (n * N ^ 5) + 3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Ico k₀ n, (d : ℝ) ^ 2 * g.stepVarN γ k / (2 * N ^ 5)) +
            (∑ k ∈ Finset.Ico k₀ n, 3 * N / (n * N ^ 5)) +
            ∑ k ∈ Finset.Ico k₀ n, 3 * d * (gridTime g (k + 1) - gridTime g k) / N ^ 5 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 1 / (2 * N ^ 3) + 1 / N ^ 3 + 3 / N ^ 3 := add_le_add (add_le_add S1 S2) S3
      _ ≤ 7 / N ^ 3 := by
          have : 0 < N ^ 3 := by positivity
          rw [div_add_div _ _ (by positivity) this.ne', div_add_div _ _ (by positivity) this.ne',
            div_le_div_iff₀ (by positivity) this]
          nlinarith [pow_pos hN0 6]
  -- the comparison with `J √γ / 4`
  have hfin : 1 / N ^ 4 + 7 / N ^ 3 ≤ J * Real.sqrt γ / 4 := by
    set t := Real.sqrt N with ht
    have ht2 : 2 ≤ t := by
      rw [ht, show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hN
    have htN : N = t ^ 2 := (Real.sq_sqrt hN0.le).symm
    have hγt : 1 / t ≤ Real.sqrt γ := by
      have h1 : 1 / N ≤ γ := by
        rw [one_div_le hN0 hγ]
        rw [one_div] at hγd
        calc 1 / γ = γ⁻¹ := one_div γ
          _ ≤ d := hγd
          _ ≤ N := hdN
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_div' 1 hN0.le, Real.sqrt_one, ← ht] at h2
    have hJγ : Real.sqrt γ ≤ J * Real.sqrt γ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hJ
    have ht0 : 0 < t := by linarith
    have h3 : 1 / N ^ 4 + 7 / N ^ 3 ≤ 1 / (4 * t) := by
      have hN4 : 1 / N ^ 4 ≤ 1 / N ^ 3 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hN1 (by norm_num))
      have h5 : (2 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht2 5
      have h6 : 8 / N ^ 3 ≤ 1 / (4 * t) := by
        rw [htN, div_le_div_iff₀ (by positivity) (by positivity)]
        have e : (t ^ 2) ^ 3 = t * t ^ 5 := by ring
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left h5 ht0.le]
      have e8 : 7 / N ^ 3 + 1 / N ^ 3 = 8 / N ^ 3 := by ring
      linarith
    have h4 : 1 / (4 * t) ≤ Real.sqrt γ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_le_iff₀ ht0] at hγt
      have := mul_le_mul_of_nonneg_left hγt (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    linarith
  linarith [hE1, hE2, hfin]

/-- `|v_k − β_k Δs_k| ≤ Δs_k²` for `γ ≤ 1` and `Δs_k ≤ 1`. -/
private theorem envelope_vβ (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ)
    (hΔ1 : gridTime g (k + 1) - gridTime g k ≤ 1) :
    |g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k)| ≤
      (gridTime g (k + 1) - gridTime g k) ^ 2 := by
  have hΔ0 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
    sub_nonneg.2 (envelope_time_mono g (Nat.le_succ k))
  have hx : Real.exp (-gridTime g (k + 1)) =
      Real.exp (-gridTime g k) * Real.exp (-(gridTime g (k + 1) - gridTime g k)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e : g.stepVarN γ k - remVar γ (gridTime g k) * (gridTime g (k + 1) - gridTime g k) =
      -(γ * Real.exp (-gridTime g k)) * (Real.exp (-(gridTime g (k + 1) - gridTime g k)) - 1 -
        -(gridTime g (k + 1) - gridTime g k)) := by
    rw [envelope_stepVar_eq]
    unfold remVar
    rw [hx]
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := -(gridTime g (k + 1) - gridTime g k))
    (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
  rw [neg_sq] at h1
  have h2 : γ * Real.exp (-gridTime g k) ≤ 1 := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (envelope_time_nonneg g k))
    nlinarith [Real.exp_pos (-gridTime g k)]
  calc γ * Real.exp (-gridTime g k) * |Real.exp (-(gridTime g (k + 1) - gridTime g k)) - 1 -
        -(gridTime g (k + 1) - gridTime g k)| ≤ 1 * (gridTime g (k + 1) - gridTime g k) ^ 2 :=
        mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = _ := one_mul _


end Err

/-! ### Arithmetic of the constants -/

open scoped Classical in
/-- `|ΔF(Z)| ≤ d ‖D²F(Z)‖`. -/
private theorem envelope_lap_le {ι : Type} [Fintype ι] (F : (ι → ℝ) → ℝ)
    (Z : ι → ℝ) : |laplacianAt F Z| ≤ Fintype.card ι * ‖iteratedFDeriv ℝ 2 F Z‖ := by
  unfold laplacianAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ y ∈ (Finset.univ : Finset ι),
      |iteratedFDeriv ℝ 2 F Z (fun _ => Pi.single y 1)| ≤ ‖iteratedFDeriv ℝ 2 F Z‖ := by
    intro y _
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 F Z).le_opNorm _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The one-step drift: `F₁ − F₀ + (v/2)ΔF₁` from the second-order time expansion, the
generator bound `|∂_sF + (β/2)ΔF| ≤ C` and `|v − βΔ| ≤ Δ²`. -/
private theorem envelope_drift_step {F0 F1 Dt L0 L1 v β Δ K C d : ℝ} (hd : 1 ≤ d) (hK : 0 ≤ K)
    (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 2) (hv : 0 ≤ v) (hvΔ : v ≤ Δ) (hvβ : |v - β * Δ| ≤ Δ ^ 2)
    (h1 : |F1 - F0 - Δ * Dt| ≤ K * Δ ^ 2) (h2 : |L1 - L0| ≤ K * Δ)
    (h3 : |Dt + β / 2 * L0| ≤ C) (hL1 : |L1| ≤ d * K) :
    |F1 - F0 + v / 2 * L1| ≤ Δ * C + 3 * d * K * Δ ^ 2 := by
  have e : F1 - F0 + v / 2 * L1 = (F1 - F0 - Δ * Dt) + Δ * (Dt + β / 2 * L0) +
      (v - β * Δ) / 2 * L0 + v / 2 * (L1 - L0) := by ring
  have hL0 : |L0| ≤ d * K + K * Δ := by
    have := abs_sub_abs_le_abs_sub L0 L1
    rw [abs_sub_comm L0 L1] at this
    linarith
  have t2 : |Δ * (Dt + β / 2 * L0)| ≤ Δ * C := by
    rw [abs_mul, abs_of_nonneg hΔ]; exact mul_le_mul_of_nonneg_left h3 hΔ
  have t3 : |(v - β * Δ) / 2 * L0| ≤ Δ ^ 2 / 2 * (d * K + K * Δ) := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul (div_le_div_of_nonneg_right hvβ zero_le_two) hL0 (abs_nonneg _)
      (by positivity)
  have t4 : |v / 2 * (L1 - L0)| ≤ Δ / 2 * (K * Δ) := by
    rw [abs_mul, abs_div, abs_two, abs_of_nonneg hv]
    exact mul_le_mul (div_le_div_of_nonneg_right hvΔ zero_le_two) h2 (abs_nonneg _)
      (by positivity)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 t2)) t3)
  have hdK : K ≤ d * K := le_mul_of_one_le_left hK hd
  have hΔK : K * Δ ≤ K / 2 := by nlinarith
  have hfin : K * Δ ^ 2 + Δ ^ 2 / 2 * (d * K + K * Δ) + Δ / 2 * (K * Δ) ≤ 3 * d * K * Δ ^ 2 := by
    have hΔ2 : 0 ≤ Δ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hΔK hΔ2, mul_le_mul_of_nonneg_left hdK hΔ2]
  linarith

/-- `K² δ = N^{-10}` for `K = N^A`, `δ = N^{-(2A+10)}`. -/
private theorem envelope_Kδ {N A : ℝ} (hN : 0 < N) :
    (N ^ A) ^ 2 * N ^ (-(2 * A + 10)) = 1 / N ^ 10 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN,
    show A * ((2 : ℕ) : ℝ) + -(2 * A + 10) = -((10 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hN.le, Real.rpow_natCast, one_div]

/-- The torus of side `l` has `l²` sites. -/
private theorem envelope_card : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-! ### The root field, the guard orders and the one-step drift -/

/-- The root field has nonnegative imaginary part: `y_a > 0` on the root domain, `ν = 0` off it. -/
private theorem envelope_im_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) (a : Site l) : 0 ≤ (rootField' H0 E γ p a).im := by
  by_cases h : p ∈ rootDomain' H0 E γ
  · have e : rootField' H0 E γ p = h.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true h)
    obtain ⟨q, hq⟩ := h.choose_spec
    rw [e]
    exact (hq.1.2.2 a).le
  · have e : rootField' H0 E γ p = 0 := by
      unfold rootField'
      exact dite_eq_right_of_eq_false (eq_false h)
    rw [e]
    simp

/-- The §5 guard at moment order `40` implies the guard at order `8` with the same bound
(`(1 + ρ)^8 ≤ (1 + ρ)^{40}`). -/
private theorem envelope_guard40 {H0 : Matrix (Site l) (Site l) ℂ} {E γ q J Ac KV K : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (h : RespGuard (stateData' H0 E γ p) q J Ac KV K 40) :
    RespGuard (stateData' H0 E γ p) q J Ac KV K 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, le_trans ?_ h4, h5, h6⟩
  set d := stateData' H0 E γ p with hd
  have hm : 0 < d.m := by
    change 0 < 1 / γ
    positivity
  have hβ : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hh : 0 ≤ d.h := div_nonneg hβ.le hm.le
  have hmass : ∀ b, 0 ≤ d.mass b := fun b => mul_nonneg hh (sq_nonneg _)
  unfold RespData.I
  refine ciSup_mono (Finite.bddAbove_range _) fun a => Finset.sum_le_sum fun b _ => ?_
  have hD : 0 ≤ d.D a b :=
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hmass a)) (hmass b))
  have hρ : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hpow : (1 + d.rho a b) ^ 8 ≤ (1 + d.rho a b) ^ 40 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (hmass b)) hD

/-- The one-step drift of a time-dependent functional `F_s` at a guard point: from the
second-order time expansion, the time regularity of the Laplacian, the second-derivative cap at the
point and the generator bound `|∂_sF + (β/2)ΔF| ≤ C`. -/
private theorem envelope_drift (g : GridNodes n) {γ δ K C : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hmesh : g.mesh ≤ δ) (hδ1 : δ ≤ 1 / 2) (hK : 0 ≤ K) (k : ℕ)
    (Fs : ℝ → (Site l → ℝ) → ℝ) (Z : Site l → ℝ)
    (hL1 : ‖iteratedFDeriv ℝ 2 (Fs (gridTime g (k + 1))) Z‖ ≤ K)
    (h1 : |Fs (gridTime g (k + 1)) Z - Fs (gridTime g k) Z -
        (gridTime g (k + 1) - gridTime g k) * deriv (fun s => Fs s Z) (gridTime g k)| ≤
      K * (gridTime g (k + 1) - gridTime g k) ^ 2)
    (h2 : |laplacianAt (Fs (gridTime g (k + 1))) Z - laplacianAt (Fs (gridTime g k)) Z| ≤
      K * (gridTime g (k + 1) - gridTime g k))
    (hgen : |deriv (fun s => Fs s Z) (gridTime g k) + remVar γ (gridTime g k) / 2 *
        laplacianAt (Fs (gridTime g k)) Z| ≤ C) :
    |Fs (gridTime g (k + 1)) Z - Fs (gridTime g k) Z +
        g.stepVarN γ k / 2 * laplacianAt (Fs (gridTime g (k + 1))) Z| ≤
      (gridTime g (k + 1) - gridTime g k) * C +
        3 * (Fintype.card (Site l) : ℝ) * K * (gridTime g (k + 1) - gridTime g k) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  have hΔ0 : 0 ≤ gridTime g (k + 1) - gridTime g k :=
    sub_nonneg.2 (envelope_time_mono g (Nat.le_succ k))
  have hΔ1 : gridTime g (k + 1) - gridTime g k ≤ 1 / 2 :=
    (envelope_step_le_mesh g k).trans (hmesh.trans hδ1)
  have hL1' := (envelope_lap_le (Fs (gridTime g (k + 1))) Z).trans
    (mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg _))
  have hvb := envelope_vβ g hγ hγ1 k (by linarith)
  obtain ⟨hv0, hvΔ⟩ := envelope_stepVar_le g hγ.le k
  have hvΔ' : g.stepVarN γ k ≤ gridTime g (k + 1) - gridTime g k :=
    hvΔ.trans (mul_le_of_le_one_left hΔ0 hγ1)
  exact envelope_drift_step hd1 hK hΔ0 hΔ1 hv0 hvΔ' hvb h1 h2 hgen hL1'

/-! ### Arithmetic of the envelope -/

/-- A node whose `log y` is within `T` of `log y₀ ≤ L` has `y ≤ e^{L+T}`. -/
private theorem envelope_y_le {L T y0 y : ℝ} (h0 : Real.log y0 ≤ L)
    (h : |Real.log y - Real.log y0| ≤ T) : y ≤ Real.exp (L + T) := by
  rcases le_or_gt y 0 with hy | hy
  · exact hy.trans (Real.exp_pos _).le
  · rw [← Real.exp_log hy]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h).2])

/-- The pathwise closing step: from the start bounds and `|log y − log y₀| ≤ T`,
`|Re ν − Re ν₀| ≤ e^{L+T} T`, the field at the node is at most `3e^{L+2T}`. -/
private theorem envelope_final {L T y0 yj re0 rej : ℝ} (hT : 0 ≤ T)
    (h0 : Real.log y0 ≤ L ∧ -Real.log y0 ≤ L ∧ |re0| ≤ Real.exp L)
    (hly : |Real.log yj - Real.log y0| ≤ T)
    (hre : |rej - re0| ≤ Real.exp (L + T) * T) :
    |rej| + |yj| + 1 / yj ≤ 3 * Real.exp (L + 2 * T) := by
  obtain ⟨hl0, hl1, hr0⟩ := h0
  have hY : Real.exp L ≤ Real.exp (L + T) := Real.exp_le_exp.2 (by linarith)
  have hyj : |yj| ≤ Real.exp (L + T) := by
    rcases eq_or_ne yj 0 with h | h
    · rw [h, abs_zero]; exact (Real.exp_pos _).le
    · rw [← Real.exp_log (abs_pos.2 h), Real.log_abs]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hly).2])
  have hinv : 1 / yj ≤ Real.exp (L + T) := by
    rcases le_or_gt yj 0 with h | h
    · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one h).trans (Real.exp_pos _).le
    · rw [← Real.exp_log (show 0 < 1 / yj by positivity), one_div, Real.log_inv]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hly).1])
  have hrej : |rej| ≤ Real.exp L + Real.exp (L + T) * T := by
    have := abs_sub_abs_le_abs_sub rej re0
    linarith
  have hexp : 3 + T ≤ 3 * Real.exp T := by linarith [Real.add_one_le_exp T]
  have e : Real.exp (L + 2 * T) = Real.exp (L + T) * Real.exp T := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hE0 : 0 ≤ Real.exp (L + T) := (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hexp hE0]

/-- The prefix threshold of `log y` against the envelope exponent: with `T ≤ 1 + t`,
`√(16κpT·Jγ/(1−q)²) + E + J√γ/2 + C J√γ T ≤ C₁(√((1+t)pγ) + (1+t)√γ)` for `E ≤ J√γ/4`,
`C₁ = 4√(κJ)/(1−q) + J(C+1)`. -/
private theorem envelope_thr {κ p J q C γ T t E : ℝ} (hκ : 0 ≤ κ) (hp : 0 ≤ p) (hJ : 0 ≤ J)
    (hq : 0 < 1 - q) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hT : T ≤ 1 + t) (ht : 0 ≤ t)
    (hE : E ≤ J * Real.sqrt γ / 4) :
    Real.sqrt (16 * κ * p * T * (J * γ / (1 - q) ^ 2)) + E + 2 * (J * Real.sqrt γ / 4) +
        C * J * Real.sqrt γ * T ≤
      (4 * Real.sqrt (κ * J) / (1 - q) + J * (C + 1)) *
        (Real.sqrt ((1 + t) * p * γ) + (1 + t) * Real.sqrt γ) := by
  set a := 4 * Real.sqrt (κ * J) / (1 - q) with ha
  set S := Real.sqrt ((1 + t) * p * γ) with hS
  have ha0 : 0 ≤ a := by positivity
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hsg : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have h1 : Real.sqrt (16 * κ * p * T * (J * γ / (1 - q) ^ 2)) ≤ a * S := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, ha, hS, div_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hq2 : 0 < (1 - q) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hq2, div_mul_cancel₀ _ hq2.ne']
    have : 0 ≤ κ * J * p * γ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hT this]
  have h2 : E + 2 * (J * Real.sqrt γ / 4) + C * J * Real.sqrt γ * T ≤
      J * (C + 1) * ((1 + t) * Real.sqrt γ) := by
    have h3 : 0 ≤ J * Real.sqrt γ := mul_nonneg hJ hsg
    have h4 : C * J * Real.sqrt γ * T ≤ C * J * Real.sqrt γ * (1 + t) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    nlinarith [mul_nonneg h3 ht]
  have h5 : 0 ≤ a * ((1 + t) * Real.sqrt γ) := mul_nonneg ha0 (by positivity)
  have h6 : 0 ≤ J * (C + 1) * S := by positivity
  nlinarith

/-- The union bound: `V · (⌊p⌋ + 1) · 2(2e^{−(D+5)p} + 2e^{−X}) ≤ V^{−D}`, `p = 1 + log V`, once
`X ≥ N/128`, `V ≤ N` and `N^{D+2}e^{−N/128} < 1/16`. -/
private theorem envelope_tail {V N D X : ℝ} (hV : 1 ≤ V) (hVN : V ≤ N) (hD : 0 < D)
    (hN : N ^ (D + 2) * Real.exp (-(1 / 128) * N) < 1 / 16) (hX : N / 128 ≤ X) :
    V * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) *
        (2 * (2 * Real.exp (-((D + 5) * (1 + Real.log V))) + 2 * Real.exp (-X))) ≤ V ^ (-D) := by
  have hV0 : 0 < V := by linarith
  have hlog : 0 ≤ Real.log V := Real.log_nonneg hV
  have hlogV : Real.log V ≤ V - 1 := Real.log_le_sub_one_of_pos hV0
  have hfl : ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * V := by
    push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 + Real.log V)
    linarith
  have hfl0 : (0 : ℝ) ≤ ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  set w := V ^ D with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hV0 _
  have e1 : Real.exp (-((D + 5) * (1 + Real.log V))) = Real.exp (-(D + 5)) / (w * V ^ 5) := by
    have : Real.exp ((D + 5) * Real.log V) = w * V ^ 5 := by
      rw [mul_comm, ← Real.rpow_def_of_pos hV0, Real.rpow_add hV0, hw,
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [show -((D + 5) * (1 + Real.log V)) = -(D + 5) - (D + 5) * Real.log V by ring,
      Real.exp_sub, this]
  have e3 : Real.exp (-(D + 5)) ≤ 1 / 32 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (32 : ℝ) ≤ Real.exp 5 := by
      rw [show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add,
        Real.exp_add]
      have h4 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      have h8 : (8 : ℝ) ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
      have h16 : (16 : ℝ) ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
      nlinarith
    calc Real.exp (-(D + 5)) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ 32⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 32 := by norm_num
  have hV5 : V ^ 2 ≤ V ^ 5 := pow_le_pow_right₀ hV (by norm_num)
  have hT1 : V * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) *
      (2 * (2 * Real.exp (-((D + 5) * (1 + Real.log V))))) ≤ w⁻¹ / 2 := by
    rw [e1]
    have hE0 : 0 ≤ Real.exp (-(D + 5)) := (Real.exp_pos _).le
    calc V * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) *
          (2 * (2 * (Real.exp (-(D + 5)) / (w * V ^ 5))))
        ≤ V * (2 * V) * (2 * (2 * ((1 / 32) / (w * V ^ 5)))) := by gcongr
      _ = V ^ 2 / V ^ 5 * (w⁻¹ / 4) := by field_simp; ring
      _ ≤ 1 * (w⁻¹ / 4) := by
          gcongr
          rw [div_le_one (by positivity)]
          exact hV5
      _ ≤ w⁻¹ / 2 := by
          have : 0 ≤ w⁻¹ := inv_nonneg.2 hw0.le
          linarith
  have hT2 : V * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) * (2 * (2 * Real.exp (-X))) ≤ w⁻¹ / 2 := by
    have h1 : V ^ (D + 2) ≤ N ^ (D + 2) := Real.rpow_le_rpow hV0.le hVN (by linarith)
    have h2 : Real.exp (-X) ≤ Real.exp (-(1 / 128) * N) := Real.exp_le_exp.2 (by linarith)
    have hN0 : 0 ≤ N ^ (D + 2) := Real.rpow_nonneg (by linarith) _
    have h3 : V ^ (D + 2) * Real.exp (-X) < 1 / 16 :=
      (mul_le_mul h1 h2 (Real.exp_pos _).le hN0).trans_lt hN
    rw [Real.rpow_add hV0, hw.symm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h3
    have he := Real.exp_pos (-X)
    have key : V * (2 * V) * (2 * (2 * Real.exp (-X))) * (2 * w) ≤ 1 := by nlinarith
    calc V * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) * (2 * (2 * Real.exp (-X)))
        ≤ V * (2 * V) * (2 * (2 * Real.exp (-X))) := by gcongr
      _ = (V * (2 * V) * (2 * (2 * Real.exp (-X))) * (2 * w)) * (w⁻¹ / 2) := by
          field_simp
      _ ≤ 1 * (w⁻¹ / 2) := mul_le_mul_of_nonneg_right key (by positivity)
      _ = w⁻¹ / 2 := one_mul _
  rw [Real.rpow_neg hV0.le, ← hw]
  have e : V * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) *
      (2 * (2 * Real.exp (-((D + 5) * (1 + Real.log V))) + 2 * Real.exp (-X))) =
      V * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) *
        (2 * (2 * Real.exp (-((D + 5) * (1 + Real.log V))))) +
      V * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) * (2 * (2 * Real.exp (-X))) := by ring
  rw [e]
  linarith


/-- `(H₀, Z) ↦ log Im ν_a(Z, s)` is Borel jointly in a real symmetric `H₀` and the potential. -/
private theorem envelope_Fly_meas {E γ : ℝ} (hγ : 0 < γ) (s : ℝ) (a : Site l) :
    Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      Real.log (rootField' p.1.1 E γ (p.2, s) a).im := by
  obtain ⟨-, hmeas, -⟩ := rootField_smooth' (l := l) E γ hγ
  have hrf := hmeas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    (f := fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) => p.1)
    (g := fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) => (p.2, s)))
  have hν : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      rootField' p.1.1 E γ (p.2, s) a := hrf.eval
  exact (Complex.measurable_im.comp hν).log

/-- `(H₀, Z) ↦ Re ν_a(Z, s)` is Borel jointly in a real symmetric `H₀` and the potential. -/
private theorem envelope_Fre_meas {E γ : ℝ} (hγ : 0 < γ) (s : ℝ) (a : Site l) :
    Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      (rootField' p.1.1 E γ (p.2, s) a).re := by
  obtain ⟨-, hmeas, -⟩ := rootField_smooth' (l := l) E γ hγ
  have hrf := hmeas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    (f := fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) => p.1)
    (g := fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) => (p.2, s)))
  have hν : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      rootField' p.1.1 E γ (p.2, s) a := hrf.eval
  exact Complex.measurable_re.comp hν

/-- `truncCap` is monotone in the order. -/
private theorem envelope_truncCap_mono (d n : ℕ) {N D D' : ℝ} (hN : 1 ≤ N) (h : D ≤ D') :
    truncCap d n N D ≤ truncCap d n N D' := by
  unfold truncCap
  refine Real.sqrt_le_sqrt ?_
  have := Real.log_nonneg hN
  nlinarith


end Helpers

/-- The envelope of (10.26) along a run from its start node, with the start bounds
`|log y| ≤ L`, `|Re ν| ≤ e^L` at node `0` as a parameter: off a conditionally small event, at every
alive node `j ≤ τ`, `|log y_j − log y_0| ≤ Θ` and `|Re ν_j| + y_j + 1/y_j ≤ 3e^{L+2Θ}`, with
`Θ = C₁(√((1+t)pγ) + (1+t)√γ)`, `t = s_j − s_0`, and `C₁` fixed before `L`. -/
private theorem envelope_core' (q J KV K40 : ℝ) (hq : 0 < q ∧ q < 1) (hJ1 : 1 ≤ J)
    (D : ℝ) (hD : 0 < D) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ gp : GuardPar, gp.q = q → gp.J = J → gp.KV = KV → gp.K40 = K40 →
      ∀ AF : ℝ, 0 ≤ AF → ∃ N0 : ℝ, ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng i L : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (A : Set (GridSpace (Site l) n Ωs)),
      GridSizes l r.γ r.g Ng r.x N0 AF D → |r.E| ≤ 4 → r.gp = gp → r.BaseOK → r.t 0 = i →
      0 ≤ i → gridTime r.g n - i ≤ pVol l → Measurable[gridPast r.k₀] r.z₀ →
      MeasurableSet[gridPast r.k₀] A → r.IsStop τ → r.AliveBefore τ → 0 ≤ L →
      (∀ ω ∈ A, ∀ a, Real.log ((r.dat ω 0).y a) ≤ L ∧ -Real.log ((r.dat ω 0).y a) ≤ L ∧
        |((r.dat ω 0).ν a).re| ≤ Real.exp L) →
      (∀ a, r.DerivCap Ng AF fun H s Z => Real.log (rootField' H r.E r.γ (Z, s) a).im) →
      (∀ a, r.DerivCap Ng AF fun H s Z => (rootField' H r.E r.γ (Z, s) a).re) →
      CondFail l (gridMeasure P) A {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧ ∃ a,
        ¬ (|Real.log ((r.dat ω j).y a) - Real.log ((r.dat ω 0).y a)| ≤
            C₁ * (Real.sqrt ((1 + (r.t j - i)) * pVol l * r.γ) +
              (1 + (r.t j - i)) * Real.sqrt r.γ) ∧
          |((r.dat ω j).ν a).re| + |(r.dat ω j).y a| + 1 / (r.dat ω j).y a ≤
            3 * Real.exp (L + 2 * (C₁ * (Real.sqrt ((1 + (r.t j - i)) * pVol l * r.γ) +
              (1 + (r.t j - i)) * Real.sqrt r.γ))))} D := by
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨Cs, hCs, hgf⟩ := envelope_guard_facts' q KV K40 ⟨hq0, hq1⟩
  have h1q : 0 < 1 - q := by linarith
  have hJ0 : 0 < J := by linarith
  have hC₁0 : 0 < 4 * Real.sqrt ((D + 5) * J) / (1 - q) + J * (Cs + 1) := by
    have : 0 ≤ 4 * Real.sqrt ((D + 5) * J) / (1 - q) := by positivity
    have : 0 < J * (Cs + 1) := by positivity
    linarith
  refine ⟨4 * Real.sqrt ((D + 5) * J) / (1 - q) + J * (Cs + 1), hC₁0,
    fun gp e1 e2 e3 e4 AF hAF => ?_⟩
  subst e1 e2 e3 e4
  have hgf := hgf gp.J gp.Ac hJ1
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D + 2) (1 / 128) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  refine ⟨max N1 4, ?_⟩
  intro l _ n Ωs _ P _ r Ng i L τ A hsz hE hgpr hbase ht0 hi0 hhor hz hA hstop _ hL0 hent hcly hcre
  subst hgpr
  obtain ⟨hγ, hγ1, hγl, hN0, hlN, hmesh, hx, hcap, hxN⟩ := hsz
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  unfold CondFail
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (s := A) (measure_ne_top _ _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hk₀ : r.k₀ ≤ n
  swap
  · refine le_trans (measureReal_mono (s₂ := ∅) ?_ (by simp))
      (by simp only [measureReal_empty]; positivity)
    rintro ω ⟨-, j, hj, -⟩
    exact hk₀ (by have := hstop.2 ω; omega)
  -- the sizes
  have hN4 : 4 ≤ Ng := (le_max_right _ _).trans hN0
  have hNpos : 0 < Ng := by linarith
  have hNt := hN1 Ng ((le_max_left _ _).trans hN0)
  have hcard := envelope_card (l := l)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  set V : ℝ := (l : ℝ) ^ 2 with hV
  set p : ℝ := 1 + Real.log V with hp
  have hpV : pVol l = p := rfl
  have hlog0 : 0 ≤ Real.log V := Real.log_nonneg hV1
  have hp1 : 1 ≤ p := by linarith
  set q := r.gp.q with hqdef
  set J := r.gp.J with hJdef
  set γ := r.γ with hγdef
  set g := r.g with hgdef
  set x := r.x with hxdef
  set k₀ := r.k₀ with hk₀def
  set K := Ng ^ AF with hKdef
  set δ := Ng ^ (-(2 * AF + 10)) with hδdef
  have hK0 : 0 ≤ K := Real.rpow_nonneg hNpos.le _
  have hK1 : 1 ≤ K := Real.one_le_rpow (by linarith) hAF
  have hKδ : K ^ 2 * δ = 1 / Ng ^ 10 := envelope_Kδ hNpos
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg hNpos.le _
  have hN10 : 1 / Ng ^ 10 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h := pow_le_pow_left₀ (by norm_num) hN4 10
    norm_num at h
    linarith
  have hδ1 : δ ≤ 1 / 2 := by
    have : δ ≤ K ^ 2 * δ := le_mul_of_one_le_left hδ0 (one_le_pow₀ hK1)
    linarith
  have hmesh' : g.mesh ≤ δ := by
    refine hmesh.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    linarith
  have hmesh10 : g.mesh ≤ Ng ^ (-(2 * AF + 10)) := hmesh'
  have hcap' : truncCap (Fintype.card (Site l)) n Ng (AF + 4) ≤ x :=
    (envelope_truncCap_mono _ _ (by linarith) (le_max_right _ _)).trans hcap
  have hd1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  have hi : gridTime g k₀ = i := ht0
  have hT : gridTime g n - gridTime g k₀ ≤ 1 + Real.log (Fintype.card (Site l)) := by
    rw [hi]
    have : Real.log ((Fintype.card (Site l) : ℕ) : ℝ) = Real.log V := by rw [hcard]
    rw [this]
    exact hhor
  have herr := envelope_err g hN4 hAF hγ hγ1 hd1 (by rw [hcard]; exact hlN)
    (by rw [hcard]; exact hγl)
    hJ1 hx hxN hcap' hmesh10 hT hk₀
  set d : ℝ := (Fintype.card (Site l) : ℝ) with hddef
  have hdV : d = V := hcard
  -- the constants of the labels
  set Bg := J * γ / (1 - q) ^ 2 with hBg
  set Dr := Cs * J * Real.sqrt γ with hDr
  set Ed := 3 * d * K with hEd
  set rA := J * Real.sqrt γ / 4 with hrA
  set η := Real.sqrt γ / Ng ^ 4 with hη
  set κ := D + 5 with hκ
  have hBg0 : 0 < Bg := by positivity
  have hDr0 : 0 ≤ Dr := by positivity
  have hEd0 : 0 ≤ Ed := by positivity
  have hrA0 : 0 < rA := by positivity
  have hη0 : 0 < η := by positivity
  have hγ2 : γ ^ 2 ≤ γ := pow_le_of_le_one hγ.le hγ1 two_ne_zero
  have hBgγ : γ ≤ Bg := by
    rw [hBg, le_div_iff₀ (by positivity)]
    have h1q1 : (1 - q) ^ 2 ≤ 1 := pow_le_one₀ h1q.le (by linarith)
    calc γ * (1 - q) ^ 2 ≤ γ * 1 := mul_le_mul_of_nonneg_left h1q1 hγ.le
      _ ≤ J * γ := by rw [mul_one]; exact le_mul_of_one_le_left hγ.le hJ1
  have hKx : d * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤ γ := by
    have e : d * K ^ 2 * x ^ 2 * γ ^ 2 * δ = d * x ^ 2 * γ ^ 2 * (K ^ 2 * δ) := by ring
    rw [e, hKδ, hdV]
    have h5 : V * x ^ 2 ≤ Ng * Ng := mul_le_mul hlN hxN (sq_nonneg _) hNpos.le
    have h6 : Ng * Ng * (1 / Ng ^ 10) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity), ← sq]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    calc V * x ^ 2 * γ ^ 2 * (1 / Ng ^ 10) = (V * x ^ 2) * (1 / Ng ^ 10) * γ ^ 2 := by ring
      _ ≤ (Ng * Ng) * (1 / Ng ^ 10) * γ := mul_le_mul (mul_le_mul_of_nonneg_right h5
          (by positivity)) hγ2 (sq_nonneg _) (by positivity)
      _ ≤ 1 * γ := mul_le_mul_of_nonneg_right h6 hγ.le
      _ = γ := one_mul _
  have hx4 : x ^ 4 ≤ Ng ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg x) hxN 2
    rw [← pow_mul] at this
    exact this
  have hAz : Ng / 128 ≤ rA ^ 2 / (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2)) := by
    have hη2 : η ^ 2 = γ / Ng ^ 8 := by
      rw [hη, div_pow, Real.sq_sqrt hγ.le]
      ring
    have hKx4 : K ^ 2 * x ^ 4 * γ ^ 2 * δ ≤ γ / Ng ^ 8 := by
      have e : K ^ 2 * x ^ 4 * γ ^ 2 * δ = x ^ 4 * γ ^ 2 * (K ^ 2 * δ) := by ring
      rw [e, hKδ]
      calc x ^ 4 * γ ^ 2 * (1 / Ng ^ 10) ≤ Ng ^ 2 * γ * (1 / Ng ^ 10) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hx4 hγ2 (sq_nonneg _) (by positivity))
              (by positivity)
        _ = γ / Ng ^ 8 := by field_simp
    have hDen : 0 < 2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2) := by
      have h2 : 0 ≤ K ^ 2 * x ^ 4 * γ ^ 2 * δ := by positivity
      have h3 := pow_pos hη0 2
      linarith
    rw [div_le_div_iff₀ (by norm_num) hDen, hη2]
    have h1 : Ng * (2 * (2 * (γ / Ng ^ 8) + 2 * (γ / Ng ^ 8))) ≤ 8 * γ := by
      have : Ng * (2 * (2 * (γ / Ng ^ 8) + 2 * (γ / Ng ^ 8))) = 8 * γ / Ng ^ 7 := by
        field_simp
        ring
      rw [this, div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    have h2 : rA ^ 2 * 128 = 8 * J ^ 2 * γ := by
      rw [hrA, div_pow, mul_pow, Real.sq_sqrt hγ.le]
      ring
    have h3' : Ng * (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * (γ / Ng ^ 8))) ≤
        Ng * (2 * (2 * (γ / Ng ^ 8) + 2 * (γ / Ng ^ 8))) :=
      mul_le_mul_of_nonneg_left (by linarith) hNpos.le
    have h4 : γ ≤ J ^ 2 * γ := le_mul_of_one_le_left hγ.le (one_le_pow₀ hJ1)
    linarith
  -- the prefix of index `N`: length `N + 1`, level and bracket
  set TN : ℕ → ℝ := fun N => (N : ℝ) + 1 with hTN
  set σN : ℕ → ℝ := fun N => Real.sqrt (8 * TN N * Bg) with hσN
  set rN : ℕ → ℝ := fun N => Real.sqrt (16 * κ * p * TN N * Bg) with hrN
  have hTN1 : ∀ N, 1 ≤ TN N := fun N => by
    simp only [hTN]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hσN0 : ∀ N, 0 < σN N := fun N => Real.sqrt_pos.2 (by have := hTN1 N; positivity)
  have hrN0 : ∀ N, 0 < rN N := fun N => Real.sqrt_pos.2 (by have := hTN1 N; positivity)
  have hσN2 : ∀ N, σN N ^ 2 = 8 * TN N * Bg := fun N =>
    Real.sq_sqrt (by have := hTN1 N; positivity)
  have hrN2 : ∀ N, rN N ^ 2 = 16 * κ * p * TN N * Bg := fun N =>
    Real.sq_sqrt (by have := hTN1 N; positivity)
  have hratio : ∀ N (Y : ℝ), 0 < Y →
      -(Y * rN N) ^ 2 / (2 * (Y * σN N) ^ 2) = -(κ * p) := fun N Y hY => by
    rw [mul_pow, mul_pow, hrN2, hσN2]
    have := hTN1 N
    field_simp
    ring
  -- the label objects
  set θ : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H} :=
    fun ω => ⟨r.H0 ω, hbase.2 ω⟩ with hθdef
  have hθ : Measurable[gridPast k₀] θ := hbase.1.subtype_mk
  set G : {H : Matrix (Site l) (Site l) ℂ // RealSym H} → ℕ → Set (Site l → ℝ) :=
    fun t k => respGuardSet' t.1 r.E γ q J r.gp.Ac r.gp.KV r.gp.K40 V 40 g k with hGdef
  have hG : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | p.2 ∈ G p.1 k} := fun k =>
    stopRun_guard_measurable r.E γ hγ _ _ _ _ _ _ _ g k
  have hsum0 : 0 ≤ ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l))
      (g.stepVarN γ k) x + Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := by
    refine Finset.sum_nonneg fun k _ => add_nonneg (mul_nonneg hK0 ?_) (mul_nonneg hEd0
      (sq_nonneg _))
    have hv := (envelope_stepVar_le g hγ.le k).1
    unfold taylorErr gaussTail
    have h1 := Real.rpow_nonneg hv (3 / 2)
    have h2 := Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card (Site l)) : (0 : ℝ) ≤ _) (3 / 2)
    positivity
  have hthr : ∀ N : ℕ, 0 ≤ rN N + Real.sqrt (γ * δ) * K * x + 2 * rA + Dr * TN N +
      ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x +
        Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := fun N => by
    have h1 := hrN0 N
    have h2 : 0 ≤ Real.sqrt (γ * δ) * K * x := by positivity
    have h3 := hsum0
    have h4 := hTN1 N
    positivity
  set thrA : ℕ → ℝ := fun N => rN N + Real.sqrt (γ * δ) * K * x + 2 * rA + Dr * TN N +
      ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x +
        Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) with hthrA
  set Y : ℕ → ℝ := fun N => Real.exp (L + thrA N) with hYdef
  have hY1 : ∀ N, 1 ≤ Y N := fun N =>
    Real.one_le_exp (by have := hthr N; simp only [hthrA]; linarith)
  have hY0 : ∀ N, 0 < Y N := fun N => by linarith [hY1 N]
  -- the facts on the guard
  have hfacts : ∀ ω k (a : Site l), ∀ Z ∈ G (θ ω) k, _ := fun ω k a Z hZ =>
    hgf l (r.H0 ω) (hbase.2 ω) r.E γ Z (gridTime g k) a hγ hγ1 hZ.1 (envelope_guard40 hγ _ hZ.2.1)
  -- the two labels on each prefix
  have hlyL : ∀ (a : Site l) (N : ℕ), ∃ S : Set (GridSpace (Site l) n Ωs),
      μ.real (A ∩ S) ≤ (2 * Real.exp (-rN N ^ 2 / (2 * σN N ^ 2)) +
          2 * Real.exp (-rA ^ 2 / (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2)))) *
        μ.real A ∧
      ∀ ω ∉ S, ∀ j : ℕ, k₀ + j ≤ n → gridTime g (k₀ + j) ≤ gridTime g k₀ + TN N →
        (frozenSeq g γ (G (θ ω)) x k₀ r.z₀ ω j).1 = true →
        |Real.log (rootField' (r.H0 ω) r.E γ ((frozenSeq g γ (G (θ ω)) x k₀ r.z₀ ω j).2,
            gridTime g (k₀ + j)) a).im -
          Real.log (rootField' (r.H0 ω) r.E γ ((frozenSeq g γ (G (θ ω)) x k₀ r.z₀ ω 0).2,
            gridTime g k₀) a).im| ≤ thrA N := fun a N => by
    have hσ2 : 6 * Bg * TN N + 2 * d * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤ σN N ^ 2 := by
      rw [hσN2]
      have h6 : Bg ≤ Bg * TN N := le_mul_of_one_le_right hBg0.le (hTN1 N)
      linarith
    obtain ⟨S, hS, hgood⟩ := envelope_label P g hγ G hG (fun _ _ => Set.univ) hx hk₀ θ hθ r.z₀ hz
      (fun t k Z => Real.log (rootField' t.1 r.E γ (Z, gridTime g k) a).im)
      (fun k => envelope_Fly_meas hγ _ a) (K := K) (δ := δ) (Dr := Dr) (Ed := Ed) (Bg := Bg)
      (r := rN N) (rA := rA) (σ := σN N) (η := η) (T := TN N) hK0 hmesh' hδ1 hEd0 hBg0.le hDr0
      (hrN0 N) hrA0 (hσN0 N) hη0 (by linarith [hTN1 N]) hσ2 A hA
      (fun ω k Z hZ => (hcly a ω k Z hZ).1)
      (fun ω k Z hZ _ => envelope_drift g hγ hγ1 hmesh' hδ1 hK0 k
        (fun s Z' => Real.log (rootField' (r.H0 ω) r.E γ (Z', s) a).im) Z
        (((hcly a ω k Z hZ).1 Z (Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _)
          (by linarith)))).2 2 (by simp)) (hcly a ω k Z hZ).2.1 (hcly a ω k Z hZ).2.2
        (hfacts ω k a Z hZ).2.1)
      (fun ω k Z hZ _ => by rw [div_div]; exact (hfacts ω (k + 1) a Z hZ).1)
    exact ⟨S, hS, fun ω hω j h1 h2 h3 => hgood ω hω j h1 h2 h3 fun _ _ => trivial⟩
  choose Sly hSly hly using hlyL
  have hreL : ∀ (a : Site l) (N : ℕ), ∃ S : Set (GridSpace (Site l) n Ωs),
      μ.real (A ∩ S) ≤ (2 * Real.exp (-(Y N * rN N) ^ 2 / (2 * (Y N * σN N) ^ 2)) +
          2 * Real.exp (-rA ^ 2 / (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2)))) *
        μ.real A ∧
      ∀ ω ∉ S, ∀ j : ℕ, k₀ + j ≤ n → gridTime g (k₀ + j) ≤ gridTime g k₀ + TN N →
        (frozenSeq g γ (G (θ ω)) x k₀ r.z₀ ω j).1 = true →
        (∀ m < j, (rootField' (r.H0 ω) r.E γ ((frozenSeq g γ (G (θ ω)) x k₀ r.z₀ ω m).2,
            gridTime g (k₀ + m)) a).im ≤ Y N) →
        |(rootField' (r.H0 ω) r.E γ ((frozenSeq g γ (G (θ ω)) x k₀ r.z₀ ω j).2,
            gridTime g (k₀ + j)) a).re -
          (rootField' (r.H0 ω) r.E γ ((frozenSeq g γ (G (θ ω)) x k₀ r.z₀ ω 0).2,
            gridTime g k₀) a).re| ≤
        Y N * rN N + Real.sqrt (γ * δ) * K * x + 2 * rA + Y N * Dr * TN N +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := fun a N => by
    have hY := hY1 N
    have hσ2 : 6 * (Y N ^ 2 * Bg) * TN N + 2 * d * K ^ 2 * x ^ 2 * γ ^ 2 * δ ≤
        (Y N * σN N) ^ 2 := by
      rw [mul_pow, hσN2]
      have hY2 : 1 ≤ Y N ^ 2 := one_le_pow₀ hY
      have h5 : γ ≤ Y N ^ 2 * Bg := le_trans hBgγ (le_mul_of_one_le_left hBg0.le hY2)
      have h6 : Y N ^ 2 * Bg ≤ Y N ^ 2 * Bg * TN N :=
        le_mul_of_one_le_right (by positivity) (hTN1 N)
      linarith
    have hdr : ∀ ω k, ∀ Z ∈ G (θ ω) k,
        Z ∈ {Z | (rootField' (θ ω).1 r.E γ (Z, gridTime g k) a).im ≤ Y N} →
        |(rootField' (θ ω).1 r.E γ (Z, gridTime g (k + 1)) a).re -
            (rootField' (θ ω).1 r.E γ (Z, gridTime g k) a).re +
            g.stepVarN γ k / 2 *
              laplacianAt (fun Z' => (rootField' (θ ω).1 r.E γ (Z', gridTime g (k + 1)) a).re) Z| ≤
          (gridTime g (k + 1) - gridTime g k) * (Y N * Dr) +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2 := by
      intro ω k Z hZ hYZ
      have hc := hcre a ω k Z hZ
      have hgen := (hfacts ω k a Z hZ).2.2.2
      have hy0 := envelope_im_nonneg (r.H0 ω) r.E γ (Z, gridTime g k) a
      exact envelope_drift g hγ hγ1 hmesh' hδ1 hK0 k
        (fun s Z' => (rootField' (r.H0 ω) r.E γ (Z', s) a).re) Z
        ((hc.1 Z (Metric.mem_closedBall_self (mul_nonneg (Real.sqrt_nonneg _)
          (by linarith)))).2 2 (by simp)) hc.2.1 hc.2.2
        (hgen.trans (mul_le_mul_of_nonneg_right hYZ (by positivity)))
    have hgr : ∀ ω k, ∀ Z ∈ G (θ ω) (k + 1),
        Z ∈ {Z | (rootField' (θ ω).1 r.E γ (Z, gridTime g (k + 1)) a).im ≤ Y N} →
        ∑ y, (fderiv ℝ (fun Z' => (rootField' (θ ω).1 r.E γ (Z', gridTime g (k + 1)) a).re) Z
          (Pi.single y 1)) ^ 2 ≤ Y N ^ 2 * Bg / remVar γ (gridTime g (k + 1)) := by
      intro ω k Z hZ hYZ
      have hy0 := envelope_im_nonneg (r.H0 ω) r.E γ (Z, gridTime g (k + 1)) a
      have hgr := (hfacts ω (k + 1) a Z hZ).2.2.1
      have hβ : 0 < remVar γ (gridTime g (k + 1)) := mul_pos hγ (Real.exp_pos _)
      refine hgr.trans ?_
      have hy2 : (rootField' (r.H0 ω) r.E γ (Z, gridTime g (k + 1)) a).im ^ 2 ≤ Y N ^ 2 :=
        pow_le_pow_left₀ hy0 hYZ 2
      have e1 : Y N ^ 2 * Bg / remVar γ (gridTime g (k + 1)) =
          Y N ^ 2 * (J * γ / ((1 - q) ^ 2 * remVar γ (gridTime g (k + 1)))) := by
        rw [hBg]
        field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_right hy2 (by positivity)
    exact envelope_label P g hγ G hG
      (fun t k => {Z | (rootField' t.1 r.E γ (Z, gridTime g k) a).im ≤ Y N}) hx hk₀ θ hθ r.z₀ hz
      (fun t k Z => (rootField' t.1 r.E γ (Z, gridTime g k) a).re)
      (fun k => envelope_Fre_meas hγ _ a) (K := K) (δ := δ) (Dr := Y N * Dr) (Ed := Ed)
      (Bg := Y N ^ 2 * Bg) (r := Y N * rN N) (rA := rA) (σ := Y N * σN N) (η := η) (T := TN N)
      hK0 hmesh' hδ1 hEd0 (by positivity) (by positivity)
      (mul_pos (hY0 N) (hrN0 N)) hrA0 (mul_pos (hY0 N) (hσN0 N)) hη0 (by linarith [hTN1 N]) hσ2
      A hA (fun ω k Z hZ => (hcre a ω k Z hZ).1) hdr hgr
  choose Sre hSre hre using hreL
  -- the pathwise inclusion
  set Np := ⌊p⌋₊ + 1 with hNp
  have hsub : A ∩ {ω | ∃ j ≤ τ ω, (r.st ω j).1 = true ∧ ∃ a,
      ¬ (|Real.log ((r.dat ω j).y a) - Real.log ((r.dat ω 0).y a)| ≤
          (4 * Real.sqrt ((D + 5) * J) / (1 - q) + J * (Cs + 1)) *
            (Real.sqrt ((1 + (r.t j - i)) * pVol l * γ) + (1 + (r.t j - i)) * Real.sqrt γ) ∧
        |((r.dat ω j).ν a).re| + |(r.dat ω j).y a| + 1 / (r.dat ω j).y a ≤
          3 * Real.exp (L + 2 * ((4 * Real.sqrt ((D + 5) * J) / (1 - q) + J * (Cs + 1)) *
            (Real.sqrt ((1 + (r.t j - i)) * pVol l * γ) + (1 + (r.t j - i)) * Real.sqrt γ))))} ⊆
      ⋃ a : Site l, ⋃ N ∈ Finset.range Np, (A ∩ Sly a N ∪ A ∩ Sre a N) := by
    rintro ω ⟨hωA, j, hjτ, halive, a, hfail⟩
    have hjn : k₀ + j ≤ n := (Nat.add_le_add_left hjτ _).trans (hstop.2 ω)
    have htj0 : gridTime g k₀ ≤ gridTime g (k₀ + j) := envelope_time_mono g (Nat.le_add_right _ _)
    set tt := r.t j - i with htt
    have htt' : tt = gridTime g (k₀ + j) - gridTime g k₀ := by rw [htt, hi]; rfl
    have htt0 : 0 ≤ tt := by rw [htt']; linarith
    have http : tt ≤ p := by
      rw [htt', ← hpV]
      have := envelope_time_mono g hjn
      rw [hi]
      linarith [hhor]
    set N := ⌊tt⌋₊ with hNdef
    have hfl1 : (N : ℝ) ≤ tt := by rw [hNdef]; exact Nat.floor_le htt0
    have hfl2 : tt < (N : ℝ) + 1 := by rw [hNdef]; exact Nat.lt_floor_add_one tt
    have hNlt : N < Np := Nat.lt_succ_of_le (Nat.floor_le_floor http)
    refine Set.mem_iUnion.2 ⟨a, Set.mem_iUnion₂.2 ⟨N, Finset.mem_range.2 hNlt, ?_⟩⟩
    by_contra hc
    have hωly : ω ∉ Sly a N := fun h => hc (Or.inl ⟨hωA, h⟩)
    have hωre : ω ∉ Sre a N := fun h => hc (Or.inr ⟨hωA, h⟩)
    have hTNt : TN N ≤ 1 + tt := by
      simp only [hTN]
      linarith
    have htjT : gridTime g (k₀ + j) ≤ gridTime g k₀ + TN N := by
      simp only [hTN]
      rw [htt'] at hfl2
      linarith
    have hpath := envelope_alive g γ (G (θ ω)) x k₀ r.z₀ ω j halive
    have h0 := hent ω hωA a
    -- the earlier nodes stay below `Y N`
    have hYm : ∀ m < j, (rootField' (r.H0 ω) r.E γ ((frozenSeq g γ (G (θ ω)) x k₀ r.z₀ ω m).2,
        gridTime g (k₀ + m)) a).im ≤ Y N := fun m hm => by
      have hm1 := hly a N ω hωly m (by omega)
        ((envelope_time_mono g (by omega)).trans htjT) (hpath m hm).1.1
      exact envelope_y_le h0.1 hm1
    have hlyj := hly a N ω hωly j hjn htjT halive
    have hrej := hre a N ω hωre j hjn htjT halive hYm
    have hthrB : Y N * rN N + Real.sqrt (γ * δ) * K * x + 2 * rA + Y N * Dr * TN N +
        ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x +
          Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) ≤ Y N * thrA N := by
      have hY := hY1 N
      have h1 : 0 ≤ Real.sqrt (γ * δ) * K * x + 2 * rA +
          ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2) := by
        have : 0 ≤ Real.sqrt (γ * δ) * K * x := by positivity
        linarith
      have e : Y N * thrA N - (Y N * rN N + Real.sqrt (γ * δ) * K * x + 2 * rA +
          Y N * Dr * TN N + ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l))
            (g.stepVarN γ k) x + Ed * (gridTime g (k + 1) - gridTime g k) ^ 2)) =
          (Y N - 1) * (Real.sqrt (γ * δ) * K * x + 2 * rA +
            ∑ k ∈ Finset.Ico k₀ n, (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x +
              Ed * (gridTime g (k + 1) - gridTime g k) ^ 2)) := by
        simp only [hthrA]
        ring
      have h2 := mul_nonneg (sub_nonneg.2 hY) h1
      linarith
    have hfin := envelope_final (L := L) (hthr N) h0 hlyj (hrej.trans hthrB)
    -- the threshold against the envelope exponent
    have hthrC : thrA N ≤ (4 * Real.sqrt ((D + 5) * J) / (1 - q) + J * (Cs + 1)) *
        (Real.sqrt ((1 + tt) * p * γ) + (1 + tt) * Real.sqrt γ) := by
      have := envelope_thr (κ := κ) (p := p) (J := J) (q := q) (C := Cs) (γ := γ) (T := TN N)
        (t := tt)
        (E := Real.sqrt (γ * δ) * K * x + ∑ k ∈ Finset.Ico k₀ n,
          (K * taylorErr (Fintype.card (Site l)) (g.stepVarN γ k) x +
            Ed * (gridTime g (k + 1) - gridTime g k) ^ 2))
        (by linarith) (by linarith) hJ0.le h1q hCs.le hγ.le hTNt htt0 (by
          rw [hEd, hddef]; exact herr)
      simp only [hthrA, hrN, hDr, hrA, hBg, hκ] at this ⊢
      linarith
    rw [hpV] at hfail
    refine hfail ⟨hlyj.trans hthrC, hfin.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  -- the measure
  have hcoef : ∀ N, 2 * Real.exp (-rN N ^ 2 / (2 * σN N ^ 2)) +
      2 * Real.exp (-rA ^ 2 / (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2))) ≤
      2 * Real.exp (-((D + 5) * (1 + Real.log V))) + 2 * Real.exp (-(Ng / 128)) := fun N => by
    have e := hratio N 1 one_pos
    simp only [one_mul] at e
    rw [neg_div, ← neg_div, e]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
    rw [neg_div]
    exact neg_le_neg hAz
  have hcoef' : ∀ N, 2 * Real.exp (-(Y N * rN N) ^ 2 / (2 * (Y N * σN N) ^ 2)) +
      2 * Real.exp (-rA ^ 2 / (2 * (2 * K ^ 2 * x ^ 4 * γ ^ 2 * δ + 2 * η ^ 2))) ≤
      2 * Real.exp (-((D + 5) * (1 + Real.log V))) + 2 * Real.exp (-(Ng / 128)) := fun N => by
    rw [hratio N (Y N) (hY0 N)]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
    rw [neg_div]
    exact neg_le_neg hAz
  have hμA : 0 ≤ μ.real A := measureReal_nonneg
  calc μ.real _ ≤ μ.real (⋃ a : Site l, ⋃ N ∈ Finset.range Np, (A ∩ Sly a N ∪ A ∩ Sre a N)) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ a : Site l, μ.real (⋃ N ∈ Finset.range Np, (A ∩ Sly a N ∪ A ∩ Sre a N)) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ a : Site l, ∑ N ∈ Finset.range Np, μ.real (A ∩ Sly a N ∪ A ∩ Sre a N) :=
        Finset.sum_le_sum fun a _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _a : Site l, ∑ _N ∈ Finset.range Np, (2 * (2 * Real.exp (-((D + 5) *
          (1 + Real.log V))) + 2 * Real.exp (-(Ng / 128))) * μ.real A) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun N _ => by
          refine (measureReal_union_le _ _).trans ?_
          have h1 := (hSly a N).trans (mul_le_mul_of_nonneg_right (hcoef N) hμA)
          have h2 := (hSre a N).trans (mul_le_mul_of_nonneg_right (hcoef' N) hμA)
          linarith
    _ = V * ((⌊1 + Real.log V⌋₊ + 1 : ℕ) : ℝ) * (2 * (2 * Real.exp (-((D + 5) *
          (1 + Real.log V))) + 2 * Real.exp (-(Ng / 128)))) * μ.real A := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ,
          nsmul_eq_mul, nsmul_eq_mul, show ((Fintype.card (Site l) : ℕ) : ℝ) = V from hdV, hNp, hp]
        ring
    _ ≤ V ^ (-D) * μ.real A :=
        mul_le_mul_of_nonneg_right (envelope_tail hV1 hlN hD hNt le_rfl) hμA

/-! ### The restart at a node of the run -/

section Restart

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The run restarted at relative node `j'` from the state there follows the run while that state
is alive. -/
private theorem envelope_shift_st (r : Run l n Ωs) (j' : ℕ) (ω : GridSpace (Site l) n Ωs)
    (h : (r.st ω j').1 = true) (m : ℕ) :
    ({ r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 } : Run l n Ωs).st ω m =
      r.st ω (j' + m) := by
  induction m with
  | zero => exact Prod.ext h.symm rfl
  | succ m ih =>
    have ih' : frozenSeq r.g r.γ (r.guard ω) r.x (r.k₀ + j') (fun ω => (r.st ω j').2) ω m =
        frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j' + m) := ih
    change frozenSeq r.g r.γ (r.guard ω) r.x (r.k₀ + j') (fun ω => (r.st ω j').2) ω (m + 1) =
      frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j' + m + 1)
    rw [envelope_succ, envelope_succ, ih', show r.k₀ + j' + m = r.k₀ + (j' + m) by omega]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state data of the restarted run at relative node `j − j'` is the state data of the run at
node `j`. -/
private theorem envelope_shift_dat (r : Run l n Ωs) (j' j : ℕ) (ω : GridSpace (Site l) n Ωs)
    (h : (r.st ω j').1 = true) (hj : j' ≤ j) :
    ({ r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 } : Run l n Ωs).st ω (j - j') =
        r.st ω j ∧
      ({ r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 } : Run l n Ωs).t (j - j') =
        r.t j ∧
      ({ r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 } : Run l n Ωs).dat ω (j - j') =
        r.dat ω j := by
  have e1 := envelope_shift_st r j' ω h (j - j')
  rw [show j' + (j - j') = j by omega] at e1
  have e2 : ({ r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 } : Run l n Ωs).t (j - j') =
      r.t j := by
    change gridTime r.g (r.k₀ + j' + (j - j')) = gridTime r.g (r.k₀ + j)
    rw [show r.k₀ + j' + (j - j') = r.k₀ + j by omega]
  refine ⟨e1, e2, ?_⟩
  unfold Run.dat
  rw [e1, e2]

end Restart

/-- The imaginary part of the root field is positive on the root domain. -/
private theorem envelope_im_pos {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (h : p ∈ rootDomain' H0 E γ) (a : Site l) :
    0 < (rootField' H0 E γ p a).im := by
  have e : rootField' H0 E γ p = h.choose := by
    unfold rootField'
    exact dite_eq_left_of_eq_true (eq_true h)
  obtain ⟨q, hq⟩ := h.choose_spec
  rw [e]
  exact hq.1.2.2 a

/-- The entry bound `max(|ν|, 1/y) ≤ e^L` with `y > 0` gives `|log y| ≤ L` and `|Re ν| ≤ e^L`. -/
private theorem envelope_entry {ν : ℂ} {L : ℝ} (hy : 0 < ν.im)
    (h : max ‖ν‖ (1 / ν.im) ≤ Real.exp L) :
    Real.log ν.im ≤ L ∧ -Real.log ν.im ≤ L ∧ |ν.re| ≤ Real.exp L := by
  have hn := (le_max_left _ _).trans h
  have hi := (le_max_right _ _).trans h
  refine ⟨(Real.log_le_iff_le_exp hy).2 (((le_abs_self _).trans (Complex.abs_im_le_norm ν)).trans
    hn), ?_, (Complex.abs_re_le_norm ν).trans hn⟩
  rw [← Real.log_inv, ← one_div]
  exact (Real.log_le_iff_le_exp (by positivity)).2 hi

/-- The threshold `Θ = C₁(√((1+t)pγ) + (1+t)√γ)` is at most `2C₁(√(1+t) + t√γ)` for `pγ ≤ 1`,
`γ ≤ 1`, `t ≥ 0`. -/
private theorem envelope_theta {C₁ p γ t : ℝ} (hC : 0 ≤ C₁) (hγ1 : γ ≤ 1) (hpγ : p * γ ≤ 1)
    (ht : 0 ≤ t) :
    C₁ * (Real.sqrt ((1 + t) * p * γ) + (1 + t) * Real.sqrt γ) ≤
      2 * C₁ * (Real.sqrt (1 + t) + t * Real.sqrt γ) := by
  have h1 : Real.sqrt ((1 + t) * p * γ) ≤ Real.sqrt (1 + t) := by
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by linarith) hpγ
  have h2 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hγ1
  have h3 : 1 ≤ Real.sqrt (1 + t) := Real.one_le_sqrt.2 (by linarith)
  have h4 : 0 ≤ t * Real.sqrt γ := mul_nonneg ht (Real.sqrt_nonneg _)
  have h5 : Real.sqrt ((1 + t) * p * γ) + (1 + t) * Real.sqrt γ ≤
      2 * (Real.sqrt (1 + t) + t * Real.sqrt γ) := by nlinarith
  calc C₁ * (Real.sqrt ((1 + t) * p * γ) + (1 + t) * Real.sqrt γ)
      ≤ C₁ * (2 * (Real.sqrt (1 + t) + t * Real.sqrt γ)) := mul_le_mul_of_nonneg_left h5 hC
    _ = 2 * C₁ * (Real.sqrt (1 + t) + t * Real.sqrt γ) := by ring

/-- The closing step of (10.26): from `|log y₀| ≤ L`, `|log y − log y₀| ≤ Θ ≤ 2C₁S` and
`|Re ν| + y + 1/y ≤ 3e^{L+2Θ}` with `y ≥ 0`, the envelope holds with `C_X = 4C₁ + 2` and any field
offset factor `c ≥ 1`. -/
private theorem envelope_close {ν0 ν : ℂ} {L Θ S C₁ c : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C₁)
    (hS : 0 ≤ S) (hΘ : Θ ≤ 2 * C₁ * S) (hc : 1 ≤ c) (hy : 0 ≤ ν.im)
    (h0 : Real.log ν0.im ≤ L ∧ -Real.log ν0.im ≤ L)
    (hly : |Real.log ν.im - Real.log ν0.im| ≤ Θ)
    (hfin : |ν.re| + |ν.im| + 1 / ν.im ≤ 3 * Real.exp (L + 2 * Θ)) :
    max ν.im (1 / ν.im) ≤ Real.exp (L + (4 * C₁ + 2) * S) ∧
      max ‖ν‖ 1 ≤ Real.exp (L + (4 * C₁ + 2) * S + (4 * C₁ + 2) * c) := by
  obtain ⟨hl1, hl2⟩ := abs_le.1 hly
  have hΘS : Θ ≤ (4 * C₁ + 2) * S := hΘ.trans (by nlinarith)
  have hΘ2 : 2 * Θ ≤ (4 * C₁ + 2) * S := by nlinarith
  refine ⟨max_le ?_ ?_, max_le ?_ ?_⟩
  · rcases hy.lt_or_eq with h | h
    · rw [← Real.exp_log h]
      exact Real.exp_le_exp.2 (by linarith [h0.1])
    · rw [← h]
      exact (Real.exp_pos _).le
  · rcases hy.lt_or_eq with h | h
    · rw [← Real.exp_log (show 0 < 1 / ν.im by positivity), one_div, Real.log_inv]
      exact Real.exp_le_exp.2 (by linarith [h0.2])
    · rw [← h, div_zero]
      exact (Real.exp_pos _).le
  · have hn := Complex.norm_le_abs_re_add_abs_im ν
    have hinv : 0 ≤ 1 / ν.im := by positivity
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 : 3 * Real.exp (L + 2 * Θ) ≤ Real.exp (2 + (L + 2 * Θ)) := by
      rw [Real.exp_add 2]
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    refine (hn.trans (by linarith)).trans (h4.trans (Real.exp_le_exp.2 ?_))
    nlinarith
  · exact Real.one_le_exp (by nlinarith)

/-- P-B (§18.2): from a restart node `k₀ + j'` with
`log max(|ν|, 1/y) ≤ i'` and `p/K ≤ c_vol`, the envelope with coefficient 1 of `i'`. -/
theorem restart_envelope' (q J KV K40 : ℝ) (hq : 0 < q ∧ q < 1) (hJ : 1 ≤ J)
    (aH D : ℝ) (hD : 0 < D) :
    ∃ CX : ℝ, 0 < CX ∧ ∃ cvol : ℝ, 0 < cvol ∧
    ∀ gp : GuardPar, gp.q = q → gp.J = J → gp.KV = KV → gp.K40 = K40 →
    ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ) (i' : ℝ) (A : Set (GridSpace (Site l) n Ωs)),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      MeasurableSet[gridPast (r.k₀ + j')] A →
      (∀ ω ∈ A, j' < τ ω ∧ ∀ x, max ‖(r.dat ω j').ν x‖ (1 / (r.dat ω j').y x) ≤ Real.exp i') →
      CondFail l (gridMeasure P) A {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧
        ¬ EnvLe (r.dat ω j)
          (i' + CX * (Real.sqrt (1 + (r.t j - r.t j')) + (r.t j - r.t j') * Real.sqrt r.γ))
          (CX * (1 + Real.log (2 + (r.t j - r.t j'))))} D := by
  obtain ⟨C₁, hC₁, Hcore⟩ := envelope_core' q J KV K40 hq hJ D hD
  refine ⟨4 * C₁ + 2, by positivity, 1, one_pos, fun gp e1 e2 e3 e4 => ?_⟩
  subst e1 e2 e3 e4
  replace Hcore := Hcore gp rfl rfl rfl rfl
  obtain ⟨c, hc, a₀, a₂, Cd, HS⟩ := derivCaps_state' gp.q ⟨hq.1.le, hq.2⟩ aH
  obtain ⟨AF1, HD⟩ := flow_derivCap gp aH c a₀ a₂ Cd hc
  refine ⟨max AF1 0, fun AF hAF => ?_⟩
  obtain ⟨N1, HC⟩ := Hcore AF ((le_max_right _ _).trans hAF)
  obtain ⟨N2, HD⟩ := HD AF ((le_max_left _ _).trans hAF)
  refine ⟨max N1 N2, ?_⟩
  intro l _ n Ωs _ P _ r Ng τ j' i' A hR hvol hstop halive hA hent
  obtain ⟨hgpr, hbase, hz, hBM, hsz, hE, hT⟩ := hR
  rcases Set.eq_empty_or_nonempty A with hA0 | ⟨ω₀, hω₀⟩
  · simp [CondFail, hA0]
  classical
  have hsz1 : GridSizes l r.γ r.g Ng r.x N1 AF D := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsz
    exact ⟨h1, h2, h3, (le_max_left _ _).trans h4, h5⟩
  have hsz2 : GridSizes l r.γ r.g Ng r.x N2 AF D := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsz
    exact ⟨h1, h2, h3, (le_max_right _ _).trans h4, h5⟩
  obtain ⟨hγ, hγ1, hγV, -, hlN, -, -, -, -⟩ := hsz
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  -- the derivative caps of `log y_a` and `Re ν_a`
  have hcaps : ∀ F : Matrix (Site l) (Site l) ℂ → ℝ → (Site l → ℝ) → ℝ,
      (∀ (H0 : Matrix (Site l) (Site l) ℂ) (s : ℝ) (Z : Site l → ℝ),
        BaseMat H0 aH ((l : ℝ) ^ 2) → 0 ≤ s → s ≤ pVol l →
        CappedPt H0 r.E r.γ gp.q ((l : ℝ) ^ 2) Z s →
        JointCap (fun p => F H0 p.2 p.1) Z s (c * ((l : ℝ) ^ 2) ^ (-a₀))
          (Cd * ((l : ℝ) ^ 2) ^ a₂)) → r.DerivCap Ng AF F :=
    fun F hF => HD l n Ωs r Ng D F hsz2 hgpr hBM hT hF
  have h1 : ∀ a, r.DerivCap Ng AF fun H s Z => Real.log (rootField' H r.E r.γ (Z, s) a).im :=
    fun a => hcaps _ fun H0 s Z hB hs hsT hcp =>
      (HS l H0 r.E r.γ ((l : ℝ) ^ 2) s Z hB hE hγ hγ1 hV1 hγV le_rfl hs hsT hcp a a).1
  have h2 : ∀ a, r.DerivCap Ng AF fun H s Z => (rootField' H r.E r.γ (Z, s) a).re :=
    fun a => hcaps _ fun H0 s Z hB hs hsT hcp =>
      (HS l H0 r.E r.γ ((l : ℝ) ^ 2) s Z hB hE hγ hγ1 hV1 hγV le_rfl hs hsT hcp a a).2.1
  -- the restart node lies before the stop, inside the guard
  have hpos : ∀ ω ∈ A, ∀ a, 0 < (r.dat ω j').y a := fun ω hω a =>
    envelope_im_pos (halive ω j' (hent ω hω).1).2.1 a
  have hent' : ∀ ω ∈ A, ∀ a, Real.log ((r.dat ω j').y a) ≤ i' ∧
      -Real.log ((r.dat ω j').y a) ≤ i' ∧ |((r.dat ω j').ν a).re| ≤ Real.exp i' :=
    fun ω hω a => envelope_entry (hpos ω hω a) ((hent ω hω).2 a)
  have hi'0 : 0 ≤ i' := by
    have := hent' ω₀ hω₀ 0
    linarith [this.1, this.2.1]
  have hjn : r.k₀ + j' ≤ n := by
    have := hstop.2 ω₀
    have := (hent ω₀ hω₀).1
    omega
  -- the restarted run and its stop
  set r' : Run l n Ωs := { r with k₀ := r.k₀ + j', z₀ := fun ω => (r.st ω j').2 } with hr'
  set τ' : GridSpace (Site l) n Ωs → ℕ := fun ω => if ω ∈ A then τ ω - j' else 0 with hτ'
  have hθ : Measurable[gridPast r.k₀] fun ω =>
      (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    hbase.1.subtype_mk
  set Gs : {H : Matrix (Site l) (Site l) ℂ // RealSym H} → ℕ → Set (Site l → ℝ) :=
    fun t k => respGuardSet' t.val r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40
      r.g k with hGs
  have hGm : ∀ k, MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | p.2 ∈ Gs p.1 k} := fun k =>
    stopRun_guard_measurable r.E r.γ hγ _ _ _ _ _ _ _ r.g k
  have hz0 := (envelope_adapted (ι := Site l) r.g r.γ Gs hGm r.x r.k₀ _ hθ r.z₀ hz j').1
  have hz' : Measurable[gridPast r'.k₀] r'.z₀ := hz0
  have hbase' : r'.BaseOK := ⟨hbase.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl, hbase.2⟩
  have hstop' : r'.IsStop τ' := by
    refine ⟨fun m => ?_, fun ω => ?_⟩
    · have hset : {ω | τ' ω ≤ m} = (A ∩ {ω | τ ω ≤ j' + m}) ∪ Aᶜ := by
        ext ω
        by_cases hω : ω ∈ A
        · simp only [hτ', hω, ite_true, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
            Set.mem_compl_iff, not_true_eq_false, or_false, true_and]
          omega
        · simp [hτ', hω]
      rw [hset]
      have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + j') ≤
          gridPast (r.k₀ + j' + m) := gridPast_mono (Nat.le_add_right _ _)
      have h2 := hstop.1 (j' + m)
      rw [← Nat.add_assoc] at h2
      exact ((hle _ hA).inter h2).union (hle _ hA).compl
    · change r.k₀ + j' + τ' ω ≤ n
      by_cases hω : ω ∈ A
      · simp only [hτ', hω, ite_true]
        have := hstop.2 ω
        have := (hent ω hω).1
        omega
      · simp only [hτ', hω, ite_false]
        omega
  have halive' : r'.AliveBefore τ' := by
    intro ω m hm
    by_cases hω : ω ∈ A
    · simp only [hτ', hω, ite_true] at hm
      have hj := (hent ω hω).1
      have e := envelope_shift_st r j' ω (halive ω j' hj).1 m
      have ha := halive ω (j' + m) (by omega)
      rw [← Nat.add_assoc] at ha
      rw [e]
      exact ha
    · simp [hτ', hω] at hm
  have ht0 : 0 ≤ r.t j' := envelope_time_nonneg r.g _
  have hhor : gridTime r.g n - r.t j' ≤ pVol l := by linarith
  have hcf := HC l n Ωs P r' Ng (r.t j') i' τ' A hsz1 hE hgpr hbase' rfl ht0 hhor hz' hA hstop'
    halive' hi'0 hent' h1 h2
  -- the inclusion of the failure events
  unfold CondFail at hcf ⊢
  refine le_trans (measure_mono ?_) hcf
  rintro ω ⟨hωA, j, hj'j, hjτ, hfail⟩
  have hj := (hent ω hωA).1
  obtain ⟨est, et, edat⟩ := envelope_shift_dat r j' j ω (halive ω j' hj).1 hj'j
  refine ⟨hωA, j - j', ?_, ?_, ?_⟩
  · simp only [hτ', hωA, ite_true]
    omega
  · rw [est]
    exact (halive ω j hjτ).1
  · by_contra hgood
    simp only [not_exists, not_not] at hgood
    refine hfail fun a => ?_
    obtain ⟨hly, hfin⟩ := hgood a
    rw [edat, et] at hly hfin
    have htj : 0 ≤ r.t j - r.t j' := sub_nonneg.2 (envelope_time_mono r.g (by omega))
    have hpγ : pVol l * r.γ ≤ 1 := by
      rw [le_div_iff₀ hγ] at hvol
      linarith
    have hΘ := envelope_theta hC₁.le hγ1 hpγ htj
    have hc1 : 1 ≤ 1 + Real.log (2 + (r.t j - r.t j')) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + (r.t j - r.t j') by linarith)]
    have hS : 0 ≤ Real.sqrt (1 + (r.t j - r.t j')) + (r.t j - r.t j') * Real.sqrt r.γ :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg htj (Real.sqrt_nonneg _))
    obtain ⟨e1, e2⟩ := envelope_close hi'0 hC₁.le hS (by linarith [hΘ]) hc1
      (envelope_im_nonneg _ _ _ _ a) ⟨(hent' ω hωA a).1, (hent' ω hωA a).2.1⟩ hly hfin
    exact ⟨e1, e2⟩

/-- P-B (§18.2): from a restart node `k₀ + j'` with
`log max(|ν|, 1/y) ≤ i'` and `p/K ≤ c_vol`, the envelope with coefficient 1 of `i'`. -/
theorem restart_envelope (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D : ℝ) (hD : 0 < D) :
    ∃ CX : ℝ, 0 < CX ∧ ∃ cvol : ℝ, 0 < cvol ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (τ : GridSpace (Site l) n Ωs → ℕ) (j' : ℕ) (i' : ℝ) (A : Set (GridSpace (Site l) n Ωs)),
      RunHyps r gp aH Ng N0 AF D → pVol l ≤ cvol / r.γ → r.IsStop τ → r.AliveBefore τ →
      MeasurableSet[gridPast (r.k₀ + j')] A →
      (∀ ω ∈ A, j' < τ ω ∧ ∀ x, max ‖(r.dat ω j').ν x‖ (1 / (r.dat ω j').y x) ≤ Real.exp i') →
      CondFail l (gridMeasure P) A {ω | ∃ j, j' ≤ j ∧ j < τ ω ∧
        ¬ EnvLe (r.dat ω j)
          (i' + CX * (Real.sqrt (1 + (r.t j - r.t j')) + (r.t j - r.t j') * Real.sqrt r.γ))
          (CX * (1 + Real.log (2 + (r.t j - r.t j'))))} D := by
  obtain ⟨CX, h1, cv, h2, H⟩ := restart_envelope' gp.q gp.J gp.KV gp.K40 ⟨hgp.1, hgp.2.1⟩ hgp.2.2.1
    aH D hD
  exact ⟨CX, h1, cv, h2, H gp rfl rfl rfl rfl⟩

end Anderson2D.Unif
