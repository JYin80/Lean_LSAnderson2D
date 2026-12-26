module

public import AndersonEdge.MainDefs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniqueness of the ground state

Two positive decaying solutions of the radial equation agree. The proof compares them through a
functional whose derivative along a solution has one sign.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

/-- `u` solves `u'' + u'/r - u + u³ = 0` and is positive on `(0, R)`, and is regular at `0`. -/
def SolvesOn (R : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ deriv u 0 = 0 ∧ 0 < u 0 ∧ ∀ r, 0 < r → r < R →
    0 < u r ∧ deriv (deriv u) r = -(deriv u r / r) + u r - u r ^ 3

/-- A positive solution on `(0, ∞)` that tends to zero. -/
def IsRadialSol (u : ℝ → ℝ) : Prop := (∀ R, SolvesOn R u) ∧ Tendsto u atTop (𝓝 0)

/-- The functional whose derivative along solutions has one sign. -/
def hFun (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  1 / 2 * r ^ (4 / 3 : ℝ) * deriv u r ^ 2 + 1 / 3 * r ^ (1 / 3 : ℝ) * u r * deriv u r +
    1 / 2 * (2 / 9 * r ^ (-(2 / 3) : ℝ) - r ^ (4 / 3 : ℝ)) * u r ^ 2 +
    1 / 4 * r ^ (4 / 3 : ℝ) * u r ^ 4

/-- The coefficient in the derivative of `hFun`. -/
def gam (r : ℝ) : ℝ := -(1 / 3 * r ^ (1 / 3 : ℝ)) - 2 / 27 * r ^ (-(5 / 3) : ℝ)

/-- The combination of `hFun` for two solutions that is monotone. -/
def xFun (u v : ℝ → ℝ) (r : ℝ) : ℝ := hFun v r - (v r / u r) ^ 2 * hFun u r

/-- `r u² (v/u)'`, the weighted Wronskian of two solutions. -/
def wron (u v : ℝ → ℝ) (s : ℝ) : ℝ := s * (deriv v s * u s - v s * deriv u s)

/-! ## Identities along solutions -/

/-- `hFun u` has derivative `gam r * u r ^ 2` along a solution of the radial equation. -/
private theorem hasDerivAt_hFun {u : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (h1 : HasDerivAt u (deriv u r) r)
    (h2 : HasDerivAt (deriv u) (-(deriv u r / r) + u r - u r ^ 3) r) :
    HasDerivAt (hFun u) (gam r * u r ^ 2) r := by
  have p (a : ℝ) : HasDerivAt (fun x : ℝ => x ^ a) (a * r ^ (a - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have e1 : r ^ (4 / 3 : ℝ) = r ^ (1 / 3 : ℝ) * r := by
    rw [← Real.rpow_add_one hr.ne']; norm_num
  have e2 : r ^ (-(2 / 3) : ℝ) = r ^ (1 / 3 : ℝ) / r := by
    rw [← Real.rpow_sub_one hr.ne']; norm_num
  have e3 : r ^ (-(5 / 3) : ℝ) = r ^ (1 / 3 : ℝ) / r / r := by
    rw [← Real.rpow_sub_one hr.ne', ← Real.rpow_sub_one hr.ne']; norm_num
  have d1 := p (4 / 3); have d2 := p (1 / 3); have d3 := p (-(2 / 3))
  rw [show (4 / 3 - 1 : ℝ) = 1 / 3 by norm_num] at d1
  rw [show (1 / 3 - 1 : ℝ) = -(2 / 3) by norm_num, e2] at d2
  rw [show (-(2 / 3) - 1 : ℝ) = -(5 / 3) by norm_num, e3] at d3
  have := ((((d1.const_mul (1 / 2)).mul (h2.pow 2)).add
    (((d2.const_mul (1 / 3)).mul h1).mul h2)).add
    ((((d3.const_mul (2 / 9)).sub d1).const_mul (1 / 2)).mul (h1.pow 2))).add
    ((d1.const_mul (1 / 4)).mul (h1.pow 4))
  refine this.congr_deriv ?_
  simp only [gam, e1, e2, e3, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

/-- The derivative of `xFun u v`, in terms of the derivative `w'` of the ratio `v / u`. -/
private theorem hasDerivAt_xFun {u v : ℝ → ℝ} {r w' : ℝ}
    (hu : HasDerivAt (hFun u) (gam r * u r ^ 2) r)
    (hv : HasDerivAt (hFun v) (gam r * v r ^ 2) r) (h0 : u r ≠ 0)
    (hw : HasDerivAt (fun s => v s / u s) w' r) :
    HasDerivAt (xFun u v) (-(2 * (v r / u r) * w' * hFun u r)) r := by
  refine (hv.sub ((hw.pow 2).mul hu)).congr_deriv ?_
  have e : (v r / u r) ^ 2 * u r ^ 2 = v r ^ 2 := by field_simp
  simp only [Pi.pow_apply]
  norm_num
  linear_combination -(gam r) * e

/-- The derivative of the weighted Wronskian `r (v' u - v u')` of two solutions. -/
private theorem hasDerivAt_wronskian {u v : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (u1 : HasDerivAt u (deriv u r) r) (v1 : HasDerivAt v (deriv v r) r)
    (u2 : HasDerivAt (deriv u) (-(deriv u r / r) + u r - u r ^ 3) r)
    (v2 : HasDerivAt (deriv v) (-(deriv v r / r) + v r - v r ^ 3) r) :
    HasDerivAt (fun s => s * (deriv v s * u s - v s * deriv u s))
      (r * u r * v r * (u r ^ 2 - v r ^ 2)) r := by
  refine ((hasDerivAt_id r).mul ((v2.mul u1).sub (v1.mul u2))).congr_deriv ?_
  simp only [id, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

/-- The value of `xFun u v` at a critical point of `v / u`. -/
private theorem xFun_critical {u v : ℝ → ℝ} {r : ℝ} (h0 : u r ≠ 0)
    (h : deriv v r * u r = v r * deriv u r) :
    xFun u v r = 1 / 4 * r ^ (4 / 3 : ℝ) * v r ^ 2 * (v r ^ 2 - u r ^ 2) := by
  have : deriv v r = v r * deriv u r / u r := by field_simp; linarith
  simp only [xFun, hFun, this]
  field_simp
  ring

/-! ## Regularity of solutions -/

/-- A solution is differentiable. -/
private theorem SolvesOn.d1 {R r : ℝ} {u : ℝ → ℝ} (h : SolvesOn R u) : HasDerivAt u (deriv u r) r :=
  (h.1.differentiable (by norm_num)).differentiableAt.hasDerivAt
/-- The derivative of a solution is continuously differentiable. -/
private theorem SolvesOn.cderiv {R : ℝ} {u : ℝ → ℝ} (h : SolvesOn R u) : ContDiff ℝ 1 (deriv u) :=
  ((contDiff_succ_iff_deriv (n := 1)).1 (by rw [one_add_one_eq_two]; exact h.1)).2.2
/-- The radial equation as a statement about the second derivative. -/
private theorem SolvesOn.d2 {R r : ℝ} {u : ℝ → ℝ} (h : SolvesOn R u) (h0 : 0 < r) (hr : r < R) :
    HasDerivAt (deriv u) (-(deriv u r / r) + u r - u r ^ 3) r := by
  rw [← (h.2.2.2 r h0 hr).2]
  exact (h.cderiv.differentiable (by norm_num)).differentiableAt.hasDerivAt
/-- The derivative of `hFun` for a solution. -/
private theorem SolvesOn.dH {R r : ℝ} {u : ℝ → ℝ} (h : SolvesOn R u) (h0 : 0 < r) (hr : r < R) :
    HasDerivAt (hFun u) (gam r * u r ^ 2) r := hasDerivAt_hFun h0 h.d1 (h.d2 h0 hr)
/-- `gam` is negative on `(0, ∞)`. -/
private theorem gam_neg {r : ℝ} (hr : 0 < r) : gam r < 0 := by
  have := Real.rpow_pos_of_pos hr (1 / 3)
  have := Real.rpow_pos_of_pos hr (-(5 / 3))
  unfold gam; linarith

/-! ## Reduction to the radial equation, decay and limits -/

/-- `dd` is the second derivative along the line through `x` in direction `e`. -/
private theorem dd_eq_deriv {Q : ℝ × ℝ → ℝ} (h : ContDiff ℝ 2 Q) (e x : ℝ × ℝ) :
    dd Q e x = deriv (deriv fun t : ℝ => Q (x + t • e)) 0 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ Q) := h.fderiv_right (by rw [one_add_one_eq_two])
  have l : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  have d : (deriv fun t : ℝ => Q (x + t • e)) = fun t => fderiv ℝ Q (x + t • e) e := by
    funext t
    exact ((h.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (l t)).deriv
  have h3 : HasFDerivAt (fderiv ℝ Q) (fderiv ℝ (fderiv ℝ Q) x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact (h1.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ Q (x + t • e)) (fderiv ℝ (fderiv ℝ Q) x e) 0 :=
    h3.comp_hasDerivAt (0 : ℝ) (l 0)
  have h5 : HasDerivAt (fun t : ℝ => fderiv ℝ Q (x + t • e) e) (fderiv ℝ (fderiv ℝ Q) x e e) 0 := by
    simpa using h4.clm_apply (hasDerivAt_const (0 : ℝ) e)
  rw [d, h5.deriv, dd, iteratedFDeriv_two_apply]
  rfl

/-- The restriction of a ground state to a half axis solves the radial equation. -/
theorem groundState_radial {Q : ℝ × ℝ → ℝ} (h : IsGroundState Q) :
    IsRadialSol fun r => Q (r, 0) := by
  obtain ⟨hC, hpos, hrad, hlim, heq⟩ := h
  have cu : ContDiff ℝ 2 fun r : ℝ => Q (r, 0) := hC.comp (contDiff_id.prodMk contDiff_const)
  have cu1 : ContDiff ℝ 1 (deriv fun r : ℝ => Q (r, 0)) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (by rw [one_add_one_eq_two]; exact cu)).2.2
  have du : ∀ r, HasDerivAt (fun r : ℝ => Q (r, 0)) (deriv (fun r : ℝ => Q (r, 0)) r) r := fun r =>
    (cu.differentiable (by norm_num)).differentiableAt.hasDerivAt
  refine ⟨fun R => ⟨cu, ?_, hpos _, fun r hr _ => ⟨hpos _, ?_⟩⟩, ?_⟩
  · have e : (fun r : ℝ => Q (r, 0)) = fun r => Q (-r, 0) := by
      funext r; exact hrad _ _ (by simp)
    have h1 := du 0
    have h2 : HasDerivAt (fun r : ℝ => Q (-r, 0)) (deriv (fun r : ℝ => Q (r, 0)) 0 * -1) 0 := by
      have := du (-0)
      rw [neg_zero] at this
      exact HasDerivAt.comp (0 : ℝ) (h₂ := fun r : ℝ => Q (r, 0)) (by simpa using this)
        (hasDerivAt_neg 0)
    rw [← e] at h2
    linarith [h1.unique h2]
  · have a : dd Q (1, 0) (r, 0) = deriv (deriv fun r : ℝ => Q (r, 0)) r := by
      rw [dd_eq_deriv hC]
      have : (fun t : ℝ => Q ((r, 0) + t • ((1, 0) : ℝ × ℝ))) =
          fun t => (fun r : ℝ => Q (r, 0)) (t + r) := by
        funext t; simp [add_comm]
      rw [this]
      have e2 : (deriv fun t : ℝ => (fun r : ℝ => Q (r, 0)) (t + r)) =
          fun t => deriv (fun r : ℝ => Q (r, 0)) (t + r) := by
        funext t; exact deriv_comp_add_const (fun r : ℝ => Q (r, 0)) r t
      rw [e2]
      refine (deriv_comp_add_const (deriv fun r : ℝ => Q (r, 0)) r 0).trans ?_
      rw [zero_add]
    have b : dd Q (0, 1) (r, 0) = deriv (fun r : ℝ => Q (r, 0)) r / r := by
      rw [dd_eq_deriv hC]
      let p : ℝ → ℝ := fun y => Real.sqrt (r ^ 2 + y ^ 2)
      have pp : ∀ y, 0 < p y := fun y => Real.sqrt_pos.2 (by positivity)
      have p0 : p 0 = r := by simp [p, Real.sqrt_sq hr.le]
      have dp : ∀ y, HasDerivAt p (y / p y) y := fun y => by
        have := (((hasDerivAt_id y).pow 2).const_add (r ^ 2)).sqrt
          (by simp only [Pi.pow_apply, id_eq, ne_eq]; positivity)
        refine this.congr_deriv ?_
        simp only [id, p]
        norm_num
        rw [mul_div_mul_left _ _ two_ne_zero]
      have : (fun t : ℝ => Q ((r, 0) + t • ((0, 1) : ℝ × ℝ))) =
          fun t => (fun r : ℝ => Q (r, 0)) (p t) := by
        funext t; exact hrad _ _
          (by
            simp only [p, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero,
              zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            rw [Real.sq_sqrt (by positivity)])
      rw [this]
      have e2 : (deriv fun t : ℝ => (fun r : ℝ => Q (r, 0)) (p t)) =
          fun t => deriv (fun r : ℝ => Q (r, 0)) (p t) / p t * t := by
        funext t
        refine ((du (p t)).comp t (dp t)).deriv.trans ?_
        ring
      rw [e2]
      have d1 : HasDerivAt (deriv fun r : ℝ => Q (r, 0))
        (deriv (deriv fun r : ℝ => Q (r, 0)) (p 0)) (p 0) :=
        (cu1.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have := ((d1.comp (0 : ℝ) (dp 0)).div (dp 0) (pp 0).ne').mul (hasDerivAt_id (0 : ℝ))
      refine this.deriv.trans ?_
      simp [p0]
    have := heq (r, 0)
    rw [a, b] at this
    linarith
  · refine hlim.comp ?_
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun r => ?_) tendsto_id
    exact (le_abs_self r).trans (le_max_left _ _)

/-- A positive decaying solution decays exponentially, and its derivative is `O(1 / r)`. -/
private theorem radial_decay {u : ℝ → ℝ} (h : IsRadialSol u) : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ r, ρ ≤ r →
    |deriv u r| ≤ C / r ∧ u r ≤ C * Real.exp (-(r / Real.sqrt 2)) := by
  have D1 : ∀ r, HasDerivAt u (deriv u r) r := fun r => (h.1 1).d1
  have D2 : ∀ r, 0 < r → HasDerivAt (deriv u) (-(deriv u r / r) + u r - u r ^ 3) r :=
    fun r hr => (h.1 (r + 1)).d2 hr (by linarith)
  have P : ∀ r, 0 < r → 0 < u r := fun r hr => ((h.1 (r + 1)).2.2.2 r hr (by linarith)).1
  obtain ⟨ρ, hρ⟩ := eventually_atTop.1 ((h.2.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)).and
    (eventually_ge_atTop 1))
  have ρ1 := (hρ ρ le_rfl).2
  have L : ∀ r, ρ ≤ r → u r < 1 := fun r hr => (hρ r hr).1
  let f : ℝ → ℝ := fun r => r * deriv u r
  have df : ∀ r, 0 < r → HasDerivAt f (r * (u r - u r ^ 3)) r := fun r hr => by
    refine ((hasDerivAt_id r).mul (D2 r hr)).congr_deriv ?_
    simp only [id]; field_simp; ring
  have fm : StrictMonoOn f (Set.Ici ρ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici ρ)
      (fun s hs => (df s (by have : ρ ≤ s := hs; linarith)).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    have hs : ρ < s := hs
    have s0 : 0 < s := by linarith
    rw [(df s s0).deriv]
    have a := P s s0
    have b := L s hs.le
    have : u s - u s ^ 3 = u s * (1 - u s) * (1 + u s) := by ring
    rw [this]
    exact mul_pos s0 (mul_pos (mul_pos a (by linarith)) (by linarith))
  have fneg : ∀ r, ρ ≤ r → f r < 0 := by
    intro r hr
    by_contra hc; push Not at hc
    have um : StrictMonoOn u (Set.Ici r) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici r)
        (fun s _ => (D1 s).continuousAt.continuousWithinAt) ?_
      intro s hs
      rw [interior_Ici] at hs
      have hs : r < s := hs
      have : 0 < s * deriv u s := hc.trans_lt (fm hr (hr.trans hs.le) hs)
      exact pos_of_mul_pos_right this (by linarith)
    have : u r ≤ 0 := by
      refine ge_of_tendsto h.2 ?_
      filter_upwards [eventually_ge_atTop r] with s hs using um.monotoneOn (Set.self_mem_Ici) hs hs
    linarith [P r (by linarith)]
  have dneg : ∀ r, ρ ≤ r → deriv u r < 0 := fun r hr => by
    have := fneg r hr
    by_contra hc; push Not at hc
    exact absurd (mul_nonneg (by linarith : (0 : ℝ) ≤ r) hc) (not_le.2 this)
  have bd : ∀ r, ρ ≤ r → |deriv u r| ≤ -f ρ / r := fun r hr => by
    rw [abs_of_neg (dneg r hr), le_div_iff₀ (by linarith)]
    have := fm.monotoneOn (Set.self_mem_Ici) hr hr
    simp only [f] at this ⊢
    linarith
  have dlim : Tendsto (deriv u) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r => -f ρ / r) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop ρ] with r hr using bd r hr
  let E : ℝ → ℝ := fun r => 1 / 2 * deriv u r ^ 2 - 1 / 2 * u r ^ 2 + 1 / 4 * u r ^ 4
  have dE : ∀ r, 0 < r → HasDerivAt E (-(deriv u r ^ 2 / r)) r := fun r hr => by
    refine ((((D2 r hr).pow 2).const_mul (1 / 2)).sub (((D1 r).pow 2).const_mul (1 / 2)) |>.add
      (((D1 r).pow 4).const_mul (1 / 4))).congr_deriv ?_
    norm_num; field_simp; ring
  have Ean : AntitoneOn E (Set.Ici ρ) := by
    have pp : ∀ s ∈ Set.Ici ρ, 0 < s := fun s hs => by have : ρ ≤ s := hs; linarith
    refine antitoneOn_of_deriv_nonpos (convex_Ici ρ)
      (fun s hs => (dE s (pp s hs)).continuousAt.continuousWithinAt)
      (fun s hs => (dE s (pp s (interior_subset hs))).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have := pp s (interior_subset hs)
    rw [(dE s this).deriv]
    exact neg_nonpos.2 (by positivity)
  have Elim : Tendsto E atTop (𝓝 0) := by
    have : Tendsto E atTop (𝓝 (1 / 2 * 0 ^ 2 - 1 / 2 * 0 ^ 2 + 1 / 4 * 0 ^ 4)) :=
      (((dlim.pow 2).const_mul (1 / 2)).sub ((h.2.pow 2).const_mul (1 / 2))).add
        ((h.2.pow 4).const_mul (1 / 4))
    rwa [show (1 / 2 * 0 ^ 2 - 1 / 2 * 0 ^ 2 + 1 / 4 * 0 ^ 4 : ℝ) = 0 by norm_num] at this
  have En : ∀ r, ρ ≤ r → 0 ≤ E r := fun r hr => by
    refine le_of_tendsto Elim ?_
    filter_upwards [eventually_ge_atTop r] with s hs using Ean hr (hr.trans hs) hs
  have s2 : 0 < Real.sqrt 2 := by positivity
  have s22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have slope : ∀ r, ρ ≤ r → u r / Real.sqrt 2 ≤ -deriv u r := fun r hr => by
    have a := P r (by linarith)
    have b := L r hr
    have c := En r hr
    have d := dneg r hr
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [div_pow, s22]
    simp only [E] at c
    have : u r ^ 4 ≤ u r ^ 2 := pow_le_pow_of_le_one a.le b.le (by norm_num)
    nlinarith
  let g : ℝ → ℝ := fun r => u r * Real.exp (r / Real.sqrt 2)
  have dg : ∀ r, HasDerivAt g
      ((deriv u r + u r / Real.sqrt 2) * Real.exp (r / Real.sqrt 2)) r := fun r => by
    refine ((D1 r).mul (((hasDerivAt_id r).div_const (Real.sqrt 2)).exp)).congr_deriv ?_
    simp only [id]; ring
  have gan : AntitoneOn g (Set.Ici ρ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici ρ)
      (fun s _ => (dg s).continuousAt.continuousWithinAt)
      (fun s _ => (dg s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(dg s).deriv]
    have := slope s (interior_subset hs)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  refine ⟨max (-f ρ) (g ρ), ρ, by linarith, fun r hr => ⟨(bd r hr).trans ?_, ?_⟩⟩
  · exact div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
  · have := gan (Set.self_mem_Ici) hr hr
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact this.trans (le_max_right _ _)

/-- `hFun u` tends to zero at infinity. -/
private theorem hFun_tendsto {u : ℝ → ℝ} (h : IsRadialSol u) : Tendsto (hFun u) atTop (𝓝 0) := by
  obtain ⟨C, ρ, hρ, hb⟩ := radial_decay h
  have P : ∀ r, 0 < r → 0 < u r := fun r hr => ((h.1 (r + 1)).2.2.2 r hr (by linarith)).1
  have A : Tendsto (fun r => r ^ (2 / 3 : ℝ) * deriv u r) atTop (𝓝 0) := by
    have t : Tendsto (fun r : ℝ => C * r ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).const_mul C
    refine squeeze_zero_norm' ?_ t
    filter_upwards [eventually_ge_atTop ρ] with r hr
    have r0 : 0 < r := by linarith
    have p := Real.rpow_pos_of_pos r0 (2 / 3)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos p]
    refine (mul_le_mul_of_nonneg_left (hb r hr).1 p.le).trans_eq ?_
    rw [show (-(1 / 3) : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub_one r0.ne']; ring
  have B : Tendsto (fun r => r ^ (2 / 3 : ℝ) * u r) atTop (𝓝 0) := by
    have t := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / 3) (1 / Real.sqrt 2)
      (by positivity)).const_mul C
    rw [mul_zero] at t
    refine squeeze_zero_norm' ?_ t
    filter_upwards [eventually_ge_atTop ρ] with r hr
    have r0 : 0 < r := by linarith
    have p := Real.rpow_pos_of_pos r0 (2 / 3)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos p, abs_of_pos (P r r0)]
    refine (mul_le_mul_of_nonneg_left (hb r hr).2 p.le).trans_eq ?_
    rw [show -(1 / Real.sqrt 2) * r = -(r / Real.sqrt 2) by ring]; ring
  have I := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have T := ((((A.pow 2).const_mul (1 / 2)).add ((((I.mul B).mul A)).const_mul (1 / 3))).add
    ((((I.pow 2).mul (B.pow 2)).const_mul (1 / 9)).sub ((B.pow 2).const_mul (1 / 2)))).add
    (((B.pow 2).mul (h.2.pow 2)).const_mul (1 / 4))
  norm_num at T
  refine T.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r r0
  have q0 : (r ^ (2 / 3 : ℝ)) ^ 2 = r ^ (1 / 3 : ℝ) * r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul r0.le, ← Real.rpow_add_one r0.ne']; norm_num
  have e1 : r ^ (4 / 3 : ℝ) = r ^ (1 / 3 : ℝ) * r := by
    rw [← Real.rpow_add_one r0.ne']; norm_num
  have e2 : r ^ (-(2 / 3) : ℝ) = r ^ (1 / 3 : ℝ) / r := by
    rw [← Real.rpow_sub_one r0.ne']; norm_num
  simp only [hFun, e1, e2, mul_pow, q0]
  have : (r⁻¹ * (r ^ (2 / 3 : ℝ) * u r) * (r ^ (2 / 3 : ℝ) * deriv u r)) =
      r ^ (1 / 3 : ℝ) * u r * deriv u r := by
    rw [show r⁻¹ * (r ^ (2 / 3 : ℝ) * u r) * (r ^ (2 / 3 : ℝ) * deriv u r) =
      r⁻¹ * (r ^ (2 / 3 : ℝ)) ^ 2 * u r * deriv u r by ring, q0]
    field_simp
  rw [this]
  field_simp

/-- `xFun u v` tends to zero at the origin. -/
private theorem xFun_zero {R : ℝ} {u v : ℝ → ℝ} (hR : 0 < R)
    (hu : SolvesOn R u) (hv : SolvesOn R v) :
    Tendsto (xFun u v) (𝓝[>] 0) (𝓝 0) := by
  have cu := hu.1.continuous
  have cv := hv.1.continuous
  have cu' := hu.cderiv.continuous
  have cv' := hv.cderiv.continuous
  have u0 := hu.2.2.1
  let Y : ℝ → ℝ := fun r =>
    1 / 2 * r ^ (4 / 3 : ℝ) * (deriv v r ^ 2 - (v r / u r) ^ 2 * deriv u r ^ 2) +
    1 / 3 * r ^ (1 / 3 : ℝ) * (v r * deriv v r - (v r / u r) ^ 2 * (u r * deriv u r)) +
    1 / 4 * r ^ (4 / 3 : ℝ) * (v r ^ 4 - (v r / u r) ^ 2 * u r ^ 4)
  have cY : ContinuousAt Y 0 := by
    have w : ContinuousAt (fun r => v r / u r) 0 := cv.continuousAt.div cu.continuousAt u0.ne'
    have r1 : ContinuousAt (fun r : ℝ => r ^ (4 / 3 : ℝ)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
    have r2 : ContinuousAt (fun r : ℝ => r ^ (1 / 3 : ℝ)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
    have a := cu.continuousAt (x := 0)
    have b := cv.continuousAt (x := 0)
    have a' := cu'.continuousAt (x := 0)
    have b' := cv'.continuousAt (x := 0)
    exact (((continuousAt_const.mul r1).mul ((b'.pow 2).sub ((w.pow 2).mul (a'.pow 2)))).add
      ((continuousAt_const.mul r2).mul ((b.mul b').sub ((w.pow 2).mul (a.mul a'))))).add
      ((continuousAt_const.mul r1).mul ((b.pow 4).sub ((w.pow 2).mul (a.pow 4))))
  have Y0 : Y 0 = 0 := by
    have e1 : (0 : ℝ) ^ (4 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have e2 : (0 : ℝ) ^ (1 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simp only [Y, e1, e2]; ring
  have t : Tendsto Y (𝓝[>] 0) (𝓝 0) := by
    have := cY.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Y0] at this
  refine t.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have pu := (hu.2.2.2 r hr.1 hr.2).1.ne'
  simp only [Y, xFun, hFun]
  field_simp
  ring

/-- `hFun u` is positive on `(0, ∞)`. -/
private theorem hFun_pos {u : ℝ → ℝ} (h : IsRadialSol u) {r : ℝ} (hr : 0 < r) : 0 < hFun u r := by
  have anti : StrictAntiOn (hFun u) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x hx => ((h.1 (x + 1)).dH hx (by linarith)).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioi] at hx
    have hx : 0 < x := hx
    rw [((h.1 (x + 1)).dH hx (by linarith)).deriv]
    exact mul_neg_of_neg_of_pos (gam_neg hx) (pow_pos ((h.1 (x + 1)).2.2.2 x hx (by linarith)).1 2)
  have h1 : hFun u (r + 1) < hFun u r := anti hr (by change (0 : ℝ) < r + 1; linarith)
      (by linarith)
  have h2 : 0 ≤ hFun u (r + 1) := by
    refine le_of_tendsto (hFun_tendsto h) ?_
    filter_upwards [eventually_ge_atTop (r + 1)] with s hs
    exact anti.antitoneOn (by change (0 : ℝ) < r + 1; linarith)
      (by change (0 : ℝ) < s; linarith) hs
  linarith

/-- The derivative of `v / u` in terms of `wron u v`. -/
private theorem hasDerivAt_ratio {u v : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (h0 : u r ≠ 0)
    (u1 : HasDerivAt u (deriv u r) r) (v1 : HasDerivAt v (deriv v r) r) :
    HasDerivAt (fun s => v s / u s) (wron u v r / (r * u r ^ 2)) r := by
  refine (v1.div u1 h0).congr_deriv ?_
  unfold wron
  field_simp

/-- If `u 0 < v 0`, then `wron u v` is negative as long as `hFun u` is positive. -/
private theorem wron_neg {R : ℝ} {u v : ℝ → ℝ} (hu : SolvesOn R u) (hv : SolvesOn R v)
    (h0 : u 0 < v 0)
    (hH : ∀ r, 0 < r → r < R → 0 < hFun u r) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    wron u v r < 0 := by
  have cu := hu.1.continuous
  have cv := hv.1.continuous
  have cW : Continuous (wron u v) := by
    unfold wron
    exact continuous_id.mul ((hv.cderiv.continuous.mul cu).sub (cv.mul hu.cderiv.continuous))
  have W0 : wron u v 0 = 0 := by simp [wron]
  -- `W` decreases on `[0, a]` as long as `v > u` inside
  have key : ∀ a, 0 < a → a < R → (∀ s, 0 < s → s < a → u s < v s) → wron u v a < 0 := by
    intro a ha haR hs
    have : StrictAntiOn (wron u v) (Set.Icc 0 a) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 a) cW.continuousOn ?_
      intro s hs'
      rw [interior_Icc] at hs'
      have s1 := hs'.2.trans haR
      rw [show deriv (wron u v) s = _ from (hasDerivAt_wronskian hs'.1 hu.d1 hv.d1
        (hu.d2 hs'.1 s1) (hv.d2 hs'.1 s1)).deriv]
      have pu := (hu.2.2.2 s hs'.1 s1).1
      have pv := (hv.2.2.2 s hs'.1 s1).1
      have := hs s hs'.1 hs'.2
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hs'.1 pu) pv) (by nlinarith)
    simpa [W0] using this (Set.left_mem_Icc.2 ha.le) (Set.right_mem_Icc.2 ha.le) ha
  by_contra hcon
  push Not at hcon
  -- `v > u` near `0`
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > (0 : ℝ), ∀ s, |s| < δ → u s < v s := by
    have := (cu.continuousAt (x := 0)).eventually_lt cv.continuousAt h0
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨δ, hδ, fun s hs => h (by simpa [Real.dist_eq] using hs)⟩
  -- the first zero
  have near : ∀ s, 0 < s → s < δ → s < R → wron u v s < 0 := fun s h1 h2 h3 =>
    key s h1 h3 fun x hx hx' => hδ' x (by rw [abs_of_pos hx]; linarith)
  have hrδ : δ ≤ r := by
    by_contra h; push Not at h
    exact absurd (near r hr h hrR) (not_lt.2 hcon)
  obtain ⟨r₁, hr₁, hmin⟩ := (isCompact_Icc.inter_right
    (isClosed_le continuous_const cW) :
      IsCompact (Set.Icc (δ / 2) r ∩ {s | 0 ≤ wron u v s})).exists_isLeast
    ⟨r, ⟨by linarith, le_rfl⟩, hcon⟩
  have p1 : 0 < r₁ := by linarith [hr₁.1.1]
  have r1R : r₁ < R := hr₁.1.2.trans_lt hrR
  have neg : ∀ s, 0 < s → s < r₁ → wron u v s < 0 := by
    intro s h1 h2
    by_cases h3 : s < δ / 2
    · exact near s h1 (by linarith) (h2.trans r1R)
    · by_contra h4
      push Not at h3 h4
      exact absurd (hmin ⟨⟨h3, h2.le.trans hr₁.1.2⟩, h4⟩) (not_le.2 h2)
  have zero : wron u v r₁ = 0 := by
    refine le_antisymm ?_ hr₁.2
    refine le_of_tendsto (cW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (wron u v) (𝓝[<] r₁) _) ?_
    filter_upwards [Ioo_mem_nhdsLT p1] with s hs using (neg s hs.1 hs.2).le
  -- `X` increases on `(0, r₁]`
  have dX : ∀ s, 0 < s → s < R → HasDerivAt (xFun u v)
      (-(2 * (v s / u s) * (wron u v s / (s * u s ^ 2)) * hFun u s)) s := fun s h1 h2 =>
    hasDerivAt_xFun (hu.dH h1 h2) (hv.dH h1 h2) (hu.2.2.2 s h1 h2).1.ne'
      (hasDerivAt_ratio h1 (hu.2.2.2 s h1 h2).1.ne' hu.d1 hv.d1)
  have mono : StrictMonoOn (xFun u v) (Set.Ioc 0 r₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 r₁)
      (fun s hs => (dX s hs.1 (hs.2.trans_lt r1R)).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Ioc] at hs
    have s1 := hs.2.trans r1R
    have pu := (hu.2.2.2 s hs.1 s1).1
    have pv := (hv.2.2.2 s hs.1 s1).1
    rw [(dX s hs.1 s1).deriv, Left.neg_pos_iff]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos (neg s hs.1 hs.2) (mul_pos hs.1 (pow_pos pu 2)))) (hH s hs.1 s1)
  have Xpos : 0 < xFun u v r₁ := by
    have h1 : 0 ≤ xFun u v (r₁ / 2) := by
      refine le_of_tendsto (xFun_zero (p1.trans r1R) hu hv) ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos p1)] with s hs
      exact (mono ⟨hs.1, by linarith [hs.2]⟩ ⟨half_pos p1, by linarith⟩ hs.2).le
    exact h1.trans_lt (mono ⟨half_pos p1, by linarith⟩ ⟨p1, le_rfl⟩ (by linarith))
  have pu := (hu.2.2.2 r₁ p1 r1R).1
  have pv := (hv.2.2.2 r₁ p1 r1R).1
  have gt1 : u r₁ < v r₁ := by
    have e : deriv v r₁ * u r₁ = v r₁ * deriv u r₁ := by
      have : r₁ * (deriv v r₁ * u r₁ - v r₁ * deriv u r₁) = 0 := zero
      linarith [(mul_eq_zero.1 this).resolve_left p1.ne']
    rw [xFun_critical pu.ne' e] at Xpos
    have := Real.rpow_pos_of_pos p1 (4 / 3)
    have := pos_of_mul_pos_right Xpos (by positivity)
    nlinarith
  -- `w` decreases on `(0, r₁]`, so `v > u` there
  have wanti : StrictAntiOn (fun s => v s / u s) (Set.Ioc 0 r₁) := by
    have dw : ∀ s, 0 < s → s < R → HasDerivAt (fun s => v s / u s) (wron u v s / (s * u s ^ 2)) s :=
      fun s h1 h2 => hasDerivAt_ratio h1 (hu.2.2.2 s h1 h2).1.ne' hu.d1 hv.d1
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₁)
      (fun s hs => (dw s hs.1 (hs.2.trans_lt r1R)).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Ioc] at hs
    have s1 := hs.2.trans r1R
    rw [(dw s hs.1 s1).deriv]
    exact div_neg_of_neg_of_pos (neg s hs.1 hs.2) (mul_pos hs.1 (pow_pos (hu.2.2.2 s hs.1 s1).1 2))
  refine absurd (key r₁ p1 r1R fun s h1 h2 => ?_) (not_lt.2 zero.ge)
  have h3 : v r₁ / u r₁ < v s / u s := wanti ⟨h1, h2.le⟩ ⟨p1, le_rfl⟩ h2
  have h4 : 1 < v r₁ / u r₁ := (one_lt_div pu).2 gt1
  exact (one_lt_div (hu.2.2.2 s h1 (h2.trans r1R)).1).1 (h4.trans h3)

/-- Of two positive decaying solutions, neither is larger than the other at the origin. -/
private theorem radial_initial_le {u v : ℝ → ℝ} (hu : IsRadialSol u)
    (hv : IsRadialSol v) : v 0 ≤ u 0 := by
  by_contra h0
  push Not at h0
  have dX : ∀ s, 0 < s → HasDerivAt (xFun u v)
      (-(2 * (v s / u s) * (wron u v s / (s * u s ^ 2)) * hFun u s)) s := fun s h1 => by
    have h2 : s < s + 1 := by linarith
    exact hasDerivAt_xFun ((hu.1 (s + 1)).dH h1 h2) ((hv.1 (s + 1)).dH h1 h2)
        ((hu.1 (s + 1)).2.2.2 s h1 h2).1.ne'
      (hasDerivAt_ratio h1 ((hu.1 (s + 1)).2.2.2 s h1 h2).1.ne' (hu.1 (s + 1)).d1 (hv.1 (s + 1)).d1)
  have mono : StrictMonoOn (xFun u v) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun s hs => (dX s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Ioi] at hs
    have hs : 0 < s := hs
    have h2 : s < s + 1 := by linarith
    have pu := ((hu.1 (s + 1)).2.2.2 s hs h2).1
    have pv := ((hv.1 (s + 1)).2.2.2 s hs h2).1
    have neg := wron_neg (hu.1 (s + 1)) (hv.1 (s + 1)) h0 (fun r hr _ => hFun_pos hu hr) hs h2
    rw [(dX s hs).deriv, Left.neg_pos_iff]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos neg (mul_pos hs (pow_pos pu 2)))) (hFun_pos hu hs)
  have h1 : 0 ≤ xFun u v (1 / 2) := by
    refine le_of_tendsto (xFun_zero one_pos (hu.1 1) (hv.1 1)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    exact (mono hs.1 (by change (0 : ℝ) < 1 / 2; norm_num) hs.2).le
  have h2 : xFun u v (1 / 2) < xFun u v 1 :=
    mono (by change (0 : ℝ) < 1 / 2; norm_num) (by change (0 : ℝ) < 1; norm_num) (by norm_num)
  have h3 : xFun u v 1 ≤ 0 := by
    refine ge_of_tendsto (hFun_tendsto hv) ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have s0 : 0 < s := by linarith
    refine (mono.monotoneOn (by change (0 : ℝ) < 1; norm_num) s0 hs).trans ?_
    have := hFun_pos hu s0
    unfold xFun
    nlinarith [mul_nonneg (sq_nonneg (v s / u s)) this.le]
  linarith

/-- Positive decaying solutions with the same value at the origin agree on `[0, ∞)`. -/
private theorem radial_of_initial {u v : ℝ → ℝ} (hu : IsRadialSol u) (hv : IsRadialSol v)
    (h0 : u 0 = v 0)
    {r : ℝ} (hr : 0 ≤ r) : u r = v r := by
  have cu := (hu.1 1).1.continuous
  have cv := (hv.1 1).1.continuous
  have hc : Continuous fun s => 1 - (v s ^ 2 + u s * v s + u s ^ 2) := by fun_prop
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r)).exists_bound_of_continuousOn
    hc.continuousOn
  let e : ℝ → ℝ := fun s => (v s - u s) ^ 2 + (deriv v s - deriv u s) ^ 2
  let g : ℝ → ℝ := fun s => e s * Real.exp (-(1 + L) * s)
  have hg : AntitoneOn g (Set.Icc 0 r) := by
    have cg : Continuous g := by
      have a := (hu.1 1).cderiv.continuous
      have b := (hv.1 1).cderiv.continuous
      change Continuous fun s => ((v s - u s) ^ 2 + (deriv v s - deriv u s) ^ 2) *
        Real.exp (-(1 + L) * s)
      fun_prop
    have dg : ∀ s, 0 < s → HasDerivAt g (((2 * (v s - u s) * (deriv v s - deriv u s) +
        2 * (deriv v s - deriv u s) * ((-(deriv v s / s) + v s - v s ^ 3) -
          (-(deriv u s / s) + u s - u s ^ 3))) - (1 + L) * e s) * Real.exp (-(1 + L) * s)) s := by
      intro s hs
      have h2 : s < s + 1 := by linarith
      have z1 := ((hv.1 (s + 1)).d1 (r := s)).sub (hu.1 (s + 1)).d1
      have z2 := ((hv.1 (s + 1)).d2 hs h2).sub ((hu.1 (s + 1)).d2 hs h2)
      have ex := ((hasDerivAt_id s).const_mul (-(1 + L))).exp
      refine (((z1.pow 2).add (z2.pow 2)).mul ex).congr_deriv ?_
      simp only [e, id, Pi.add_apply, Pi.pow_apply, Pi.sub_apply]
      norm_num
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) cg.continuousOn ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (dg s hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(dg s hs.1).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have hb := hL s ⟨hs.1.le, hs.2.le⟩
      rw [Real.norm_eq_abs, abs_le] at hb
      set z := v s - u s
      set y := deriv v s - deriv u s
      set c := 1 - (v s ^ 2 + u s * v s + u s ^ 2)
      have e1 : 2 * z * y + 2 * y * ((-(deriv v s / s) + v s - v s ^ 3) -
          (-(deriv u s / s) + u s - u s ^ 3)) = 2 * (1 + c) * (z * y) - 2 * y ^ 2 / s := by
        simp only [z, y, c]; field_simp; ring
      have e2 : 0 ≤ 2 * y ^ 2 / s := div_nonneg (by positivity) hs.1.le
      rw [e1]
      change _ - (1 + L) * (z ^ 2 + y ^ 2) ≤ 0
      have hL0 : 0 ≤ L := by linarith
      nlinarith [sq_nonneg (z - y), sq_nonneg (z + y),
        mul_nonneg (by linarith : 0 ≤ L - c) (sq_nonneg (z + y)),
        mul_nonneg (by linarith : 0 ≤ L + c) (sq_nonneg (z - y))]
  have h1 := hg (Set.left_mem_Icc.2 hr) (Set.right_mem_Icc.2 hr) hr
  have h2 : g 0 = 0 := by simp [g, e, h0, (hu.1 1).2.1, (hv.1 1).2.1]
  rw [h2] at h1
  have h3 : e r ≤ 0 := by
    by_contra h; push Not at h
    exact absurd h1 (not_le.2 (mul_pos h (Real.exp_pos _)))
  have h4 : (v r - u r) ^ 2 ≤ 0 := by
    have : e r = (v r - u r) ^ 2 + (deriv v r - deriv u r) ^ 2 := rfl
    nlinarith [sq_nonneg (deriv v r - deriv u r)]
  nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg _))]

/-- The radial equation has at most one positive decaying solution. -/
theorem radial_unique {u v : ℝ → ℝ} (hu : IsRadialSol u) (hv : IsRadialSol v) {r : ℝ}
    (hr : 0 ≤ r) : u r = v r :=
  radial_of_initial hu hv (le_antisymm (radial_initial_le hv hu) (radial_initial_le hu hv)) hr

/-- There is at most one ground state, §6.2 [ext:5.2]; proved here, cited in the paper. -/
theorem groundState_unique {Q Q' : ℝ × ℝ → ℝ} (h : IsGroundState Q) (h' : IsGroundState Q') :
    Q = Q' := by
  funext x
  have hs : x.1 ^ 2 + x.2 ^ 2 = (Real.sqrt (x.1 ^ 2 + x.2 ^ 2)) ^ 2 + (0 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [h.2.2.1 x (Real.sqrt (x.1 ^ 2 + x.2 ^ 2), 0) hs,
    h'.2.2.1 x (Real.sqrt (x.1 ^ 2 + x.2 ^ 2), 0) hs]
  exact radial_unique (groundState_radial h) (groundState_radial h') (Real.sqrt_nonneg _)

end AndersonEdge
