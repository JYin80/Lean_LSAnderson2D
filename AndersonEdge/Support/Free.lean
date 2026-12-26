module

public import AndersonEdge.Curve.Torus
public import AndersonEdge.Support.Box
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The concentration curve of the free ground state and the choice of the square

The curve of the ground state of the square of half side `d` at radius `r` is
`cosMass (r / d) ^ 2`, and for `r₁ < r₂` there is a square whose half-mass radius lies strictly
between them, §71.3 [ss:support:3].
-/

@[expose] public section

open MeasureTheory

open AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- The mass of the density `cos² (π s / 2)` on `[-1, 1]` in the centered interval of half length
`τ`, §71.3 [ss:support:3]. -/
def cosMass (τ : ℝ) : ℝ := if τ < 1 then τ + Real.sin (Real.pi * τ) / Real.pi else 1

/-- The mass is continuous and monotone, with values `0` at `0` and `1` from `1` on. -/
theorem cosMass_mono : Continuous cosMass ∧ Monotone cosMass ∧ cosMass 0 = 0 ∧
    (∀ τ, 1 ≤ τ → cosMass τ = 1) ∧ StrictMonoOn cosMass (Set.Icc 0 1) := by
  set F : ℝ → ℝ := fun s => s + Real.sin (Real.pi * s) / Real.pi with hF
  have hF1 : F 1 = 1 := by simp [hF]
  have e : cosMass = fun τ => F (min τ 1) := by
    funext τ
    unfold cosMass
    split_ifs with h
    · rw [min_eq_left h.le]
    · rw [min_eq_right (not_lt.1 h), hF1]
  have hd : ∀ s, HasDerivAt F (1 + Real.cos (Real.pi * s)) s := by
    intro s
    have h1 := (((hasDerivAt_id s).const_mul Real.pi).sin).div_const Real.pi
    refine ((hasDerivAt_id s).add h1).congr_deriv ?_
    simp only [id_eq, mul_one]
    rw [mul_div_cancel_right₀ _ Real.pi_ne_zero]
  have hc : Continuous F := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hm : Monotone F := by
    refine monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt) fun s => ?_
    rw [(hd s).deriv]
    linarith [Real.neg_one_le_cos (Real.pi * s)]
  have hs : StrictMonoOn F (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    have h1 : Real.cos Real.pi < Real.cos (Real.pi * s) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1.le) le_rfl
        (mul_lt_of_lt_one_right Real.pi_pos hs.2)
    rw [Real.cos_pi] at h1
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e]
    exact hc.comp (continuous_id.min continuous_const)
  · rw [e]
    exact fun a b hab => hm (min_le_min_right _ hab)
  · simp [cosMass]
  · exact fun τ hτ => ite_eq_right (not_lt.2 hτ)
  · intro a ha b hb hab
    rw [e]
    simp only [min_eq_left ha.2, min_eq_left hb.2]
    exact hs ha hb hab

/-! ### The profile of one coordinate -/

/-- The density `cos² (π u / 2)` on `[-1, 1]`, zero outside. -/
def free_profile (u : ℝ) : ℝ := Real.cos (Real.pi * min |u| 1 / 2) ^ 2

private lemma free_profile_continuous : Continuous free_profile := by
  unfold free_profile
  fun_prop

private lemma free_profile_nonneg (u : ℝ) : 0 ≤ free_profile u := sq_nonneg _

private lemma free_profile_le_one (u : ℝ) : free_profile u ≤ 1 := Real.cos_sq_le_one _

private lemma free_profile_inside {u : ℝ} (hu : |u| ≤ 1) :
    free_profile u = Real.cos (Real.pi * u / 2) ^ 2 := by
  have e : Real.pi * |u| / 2 = |Real.pi * u / 2| := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  rw [free_profile, min_eq_left hu, e, Real.cos_abs]

private lemma free_profile_outside {u : ℝ} (hu : 1 ≤ |u|) : free_profile u = 0 := by
  rw [free_profile, min_eq_right hu, mul_one, Real.cos_pi_div_two, zero_pow two_ne_zero]

private lemma free_profile_lip (u v : ℝ) :
    |free_profile u - free_profile v| ≤ Real.pi / 2 * |u - v| := by
  have e : ∀ w, free_profile w = 1 / 2 + Real.cos (Real.pi * min |w| 1) / 2 := fun w => by
    rw [free_profile, Real.cos_sq, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  have h1 : |min |u| 1 - min |v| 1| ≤ |u - v| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    exact abs_abs_sub_abs_le_abs_sub u v
  have h2 := Real.abs_cos_sub_cos_le (Real.pi * min |u| 1) (Real.pi * min |v| 1)
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)
  have e2 : free_profile u - free_profile v =
      (Real.cos (Real.pi * min |u| 1) - Real.cos (Real.pi * min |v| 1)) / 2 := by
    rw [e, e]
    ring
  rw [e2, abs_div, abs_two]
  linarith

/-- The integral of the profile over `[-a, a]`, `a ≤ 1`. -/
private lemma free_profile_integral {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ u in -a..a, free_profile u = a + Real.sin (Real.pi * a) / Real.pi := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => u / 2 + Real.sin (Real.pi * u) / (2 * Real.pi))
      (Real.cos (Real.pi * u / 2) ^ 2) u := by
    intro u
    have h1 := (((hasDerivAt_id u).const_mul Real.pi).sin).div_const (2 * Real.pi)
    refine (((hasDerivAt_id u).div_const 2).add h1).congr_deriv ?_
    rw [Real.cos_sq, mul_div_cancel₀ _ (two_ne_zero' ℝ), id_eq, mul_one,
      mul_div_mul_right _ _ Real.pi_ne_zero]
  have e : Set.EqOn free_profile (fun u => Real.cos (Real.pi * u / 2) ^ 2) (Set.uIcc (-a) a) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    exact free_profile_inside (abs_le.2 ⟨by linarith [hu.1], hu.2.trans ha1⟩)
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (Continuous.intervalIntegrable (by fun_prop) _ _), mul_neg, Real.sin_neg]
  ring

/-- The centred window of half length `τ` carries the mass `cosMass τ`. -/
private lemma free_window_centre {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ u in -τ..τ, free_profile u = cosMass τ := by
  unfold cosMass
  split_ifs with h
  · exact free_profile_integral hτ h.le
  · rw [not_lt] at h
    have hi : ∀ a b : ℝ, IntervalIntegrable free_profile volume a b :=
      fun a b => free_profile_continuous.intervalIntegrable a b
    have h1 : ∫ u in -τ..(-1), free_profile u = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact free_profile_outside (le_abs.2 (Or.inr (by linarith [hu.2])))
    have h2 : ∫ u in (1 : ℝ)..τ, free_profile u = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le h] at hu
      exact free_profile_outside (le_abs.2 (Or.inl hu.1))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-τ) (-1)) (hi (-1) τ),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 1) (hi 1 τ), h1, h2,
      free_profile_integral zero_le_one le_rfl, mul_one, Real.sin_pi]
    ring

/-- A window of half length `τ` has at most the mass of the centred one. -/
private lemma free_window_le {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    ∫ u in (c - τ)..(c + τ), free_profile u ≤ cosMass τ := by
  have hi : ∀ a b : ℝ, IntervalIntegrable free_profile volume a b :=
    fun a b => free_profile_continuous.intervalIntegrable a b
  set M : ℝ → ℝ := fun c => ∫ u in (c - τ)..(c + τ), free_profile u with hM
  have hd : ∀ x, HasDerivAt M (free_profile (x + τ) - free_profile (x - τ)) x := by
    intro x
    have hP : ∀ y, HasDerivAt (fun y => ∫ u in (0 : ℝ)..y, free_profile u) (free_profile y) y :=
      fun y => (free_profile_continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
    have e : M = fun x => (∫ u in (0 : ℝ)..(x + τ), free_profile u) -
        ∫ u in (0 : ℝ)..(x - τ), free_profile u := by
      funext y
      exact (intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)).symm
    rw [e]
    exact ((hP (x + τ)).comp_add_const x τ).sub ((hP (x - τ)).comp_sub_const x τ)
  have hanti : AntitoneOn M (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(hd x).deriv, sub_nonpos]
    have habs : |x - τ| ≤ |x + τ| := by
      rw [abs_of_nonneg (add_nonneg hx0.le hτ)]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h1 : min |x - τ| 1 ≤ min |x + τ| 1 := min_le_min_right _ habs
    have h0 : ∀ w : ℝ, 0 ≤ Real.pi * min |w| 1 / 2 := fun w => by
      have : 0 ≤ min |w| 1 := le_min (abs_nonneg _) zero_le_one
      positivity
    have h2 : ∀ w : ℝ, Real.pi * min |w| 1 / 2 ≤ Real.pi / 2 := fun w => by
      have := mul_le_mul_of_nonneg_left (min_le_right |w| 1) Real.pi_pos.le
      linarith
    refine pow_le_pow_left₀ (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [h0 (x + τ), Real.pi_pos], h2 _⟩) ?_ 2
    exact Real.cos_le_cos_of_nonneg_of_le_pi (h0 _) ((h2 _).trans (by linarith [Real.pi_pos]))
      (by linarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le])
  have h0 : M 0 = cosMass τ := by
    simp only [hM, zero_sub, zero_add]
    exact free_window_centre hτ
  have key : ∀ x, 0 ≤ x → M x ≤ cosMass τ := fun x hx =>
    h0 ▸ hanti (Set.self_mem_Ici) hx hx
  rcases le_total 0 c with hc | hc
  · exact key c hc
  · have e : M c = M (-c) := by
      have h1 := intervalIntegral.integral_comp_neg (a := c - τ) (b := c + τ) free_profile
      have h2 : ∀ u, free_profile (-u) = free_profile u := fun u => by
        simp only [free_profile, abs_neg]
      simp only [h2] at h1
      simp only [hM]
      rw [h1, neg_add', neg_sub, sub_eq_neg_add τ c]
    exact e.le.trans (key _ (neg_nonneg.2 hc))

/-- The choice of the square `D` and of the margin, §71.3 [ss:support:3]. -/
theorem exists_box_side {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) : ∃ d α : ℝ, 0 < d ∧ 0 < α ∧
    cosMass (r₁ / d) ^ 2 ≤ 1 / 2 - 4 * α ∧ 1 / 2 + 4 * α ≤ cosMass (r₂ / d) ^ 2 := by
  obtain ⟨hc, hm, h0, h1, hs⟩ := cosMass_mono
  have hs2 : (1 / 2 : ℝ) = Real.sqrt (1 / 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  set y := Real.sqrt (1 / 2) with hy
  have y0 : 0 < y := Real.sqrt_pos.2 (by norm_num)
  have y1 : y < 1 := by rw [hy, Real.sqrt_lt' one_pos]; norm_num
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
    (show y ∈ Set.Icc (cosMass 0) (cosMass 1) by rw [h0, h1 1 le_rfl]; exact ⟨y0.le, y1.le⟩)
  have t0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by rw [← h, h0] at e; exact y0.ne e
  have t1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by rw [h, h1 1 le_rfl] at e; exact y1.ne' e
  set d := (r₁ + r₂) / (2 * t) with hd
  have hd0 : 0 < d := div_pos (by linarith) (by linarith)
  have a1 : r₁ / d < t := by rw [div_lt_iff₀ hd0, hd]; field_simp; linarith
  have a2 : t < r₂ / d := by rw [lt_div_iff₀ hd0, hd]; field_simp; linarith
  have b1 : cosMass (r₁ / d) < y := e ▸ hs ⟨(div_pos h₁ hd0).le, by linarith⟩ ht a1
  have b2 : y < cosMass (r₂ / d) := by
    rcases lt_or_ge (r₂ / d) 1 with h | h
    · exact e ▸ hs ht ⟨(div_pos (h₁.trans h₂) hd0).le, h.le⟩ a2
    · rw [h1 _ h]; exact y1
  have b0 : 0 ≤ cosMass (r₁ / d) := h0 ▸ hm (div_pos h₁ hd0).le
  have c1 : cosMass (r₁ / d) ^ 2 < 1 / 2 := by rw [hs2]; exact pow_lt_pow_left₀ b1 b0 two_ne_zero
  have c2 : 1 / 2 < cosMass (r₂ / d) ^ 2 := by rw [hs2]; exact pow_lt_pow_left₀ b2 y0.le two_ne_zero
  refine ⟨d, min (1 / 2 - cosMass (r₁ / d) ^ 2) (cosMass (r₂ / d) ^ 2 - 1 / 2) / 4, hd0, ?_, ?_, ?_⟩
  · have := lt_min (sub_pos.2 c1) (sub_pos.2 c2); positivity
  · have := min_le_left (1 / 2 - cosMass (r₁ / d) ^ 2) (cosMass (r₂ / d) ^ 2 - 1 / 2); linarith
  · have := min_le_right (1 / 2 - cosMass (r₁ / d) ^ 2) (cosMass (r₂ / d) ^ 2 - 1 / 2); linarith

/-! ### The density of the discrete ground state in one coordinate -/

/-- The step density in one coordinate of the ground state of a square with centre `q`. -/
def free_step (h : ℝ) (n : ℕ) (q : ZMod N) (s : ℝ) : ℝ :=
  free_profile ((((⌊s / h⌋ : ZMod N) - q).valMinAbs : ℝ) / (n + 1)) / (h * (n + 1))

omit [NeZero N] in
private lemma free_step_nonneg {h : ℝ} (hh : 0 < h) (n : ℕ) (q : ZMod N) (s : ℝ) :
    0 ≤ free_step h n q s :=
  div_nonneg (free_profile_nonneg _) (by positivity)

omit [NeZero N] in
private lemma free_step_integrable {h : ℝ} (hh : 0 < h) (n : ℕ) (q : ZMod N) (a b : ℝ) :
    IntervalIntegrable (free_step h n q) volume a b := by
  have hm : Measurable (free_step h n q) :=
    (Measurable.of_discrete (f := fun k : ℤ =>
      free_profile (((((k : ZMod N)) - q).valMinAbs : ℝ) / (n + 1)) / (h * (n + 1)))).comp
      (Int.measurable_floor.comp (measurable_id.div_const h))
  refine intervalIntegrable_iff.2 (Measure.integrableOn_of_bounded (M := 1 / (h * (n + 1)))
    measure_Ioc_lt_top.ne hm.aestronglyMeasurable (ae_of_all _ fun s => ?_))
  rw [Real.norm_of_nonneg (free_step_nonneg hh n q s)]
  exact div_le_div_of_nonneg_right (free_profile_le_one _) (by positivity)

omit [NeZero N] in
private lemma free_step_periodic {h : ℝ} (hh : 0 < h) (n : ℕ) (q : ZMod N) :
    Function.Periodic (free_step h n q) (N * h) := by
  intro s
  have e : (s + N * h) / h = s / h + (N : ℕ) := by
    rw [add_div, mul_div_cancel_right₀ _ hh.ne']
  simp only [free_step, e, Int.floor_add_natCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
    add_zero]

/-- Near the centre the step density is close to the rescaled profile. -/
private lemma free_step_near {h r : ℝ} (hh : 0 < h) (n : ℕ)
    (hN : 2 * (h * (n + 1)) + 2 * r ≤ N * h) (hN2 : h * (n + 1) + h / 2 ≤ N * h / 2)
    (q : ZMod N) {s : ℝ} (hs : |s - h * (q.val + 1 / 2)| ≤ N * h / 2 + r) :
    |free_step h n q s - free_profile ((s - h * (q.val + 1 / 2)) / (h * (n + 1))) / (h * (n + 1))| ≤
      Real.pi * h / (4 * (h * (n + 1)) ^ 2) := by
  set D : ℝ := h * (n + 1) with hD
  have hD0 : 0 < D := by positivity
  set t := s - h * (q.val + 1 / 2) with ht
  set j : ℤ := ⌊s / h⌋ - q.val with hj
  set k : ℤ := ((j : ZMod N)).valMinAbs with hk
  have hcast : (⌊s / h⌋ : ZMod N) - q = (j : ZMod N) := by
    rw [hj, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨i, hi⟩ : (N : ℤ) ∣ j - k := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, hk, ZMod.coe_valMinAbs]
  have hjk : (j : ℝ) = k + N * i := by
    have : j = k + N * i := by omega
    exact_mod_cast this
  have htj : |h * j - t| ≤ h / 2 := by
    have h1 := Int.floor_le (s / h)
    have h2 := Int.lt_floor_add_one (s / h)
    rw [le_div_iff₀ hh] at h1
    rw [div_lt_iff₀ hh] at h2
    have e : h * j - t = h * ⌊s / h⌋ - s + h / 2 := by
      rw [hj, ht, Int.cast_sub, Int.cast_natCast]
      ring
    rw [e, abs_le]
    constructor <;> linarith
  have hscale : ∀ x : ℝ, D ≤ |x| → free_profile (x / D) = 0 := fun x hx =>
    free_profile_outside (by rwa [abs_div, abs_of_pos hD0, one_le_div hD0])
  -- the copy of the profile that the cell of `s` belongs to has the value at `t`
  have hcopy : free_profile ((t - N * h * i) / D) = free_profile (t / D) := by
    rcases eq_or_ne i 0 with hi0 | hi0
    · rw [hi0, Int.cast_zero, mul_zero, sub_zero]
    have hNh : (0 : ℝ) ≤ N * h := by positivity
    have hi1 : (1 : ℝ) ≤ |(i : ℝ)| := by exact_mod_cast Int.one_le_abs hi0
    have hk2 : 2 * |(k : ℝ)| ≤ N := by
      have h1 := ZMod.natAbs_valMinAbs_le (j : ZMod N)
      rw [← hk] at h1
      have h2 : 2 * k.natAbs ≤ N := by omega
      have h3 : ((2 * k.natAbs : ℕ) : ℝ) ≤ N := by exact_mod_cast h2
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs] at h3
    have hjbig : (N : ℝ) / 2 ≤ |(j : ℝ)| := by
      have h1 := abs_sub_abs_le_abs_add ((N : ℝ) * i) k
      rw [add_comm ((N : ℝ) * i), ← hjk, abs_mul, Nat.abs_cast] at h1
      have h2 := mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg (α := ℝ) N)
      linarith
    have h3 : D ≤ |t| := by
      have h1 := abs_sub_abs_le_abs_sub (h * j) t
      rw [abs_mul, abs_of_pos hh] at h1
      have h2 := mul_le_mul_of_nonneg_left hjbig hh.le
      linarith
    have h4 : D ≤ |t - N * h * i| := by
      have h1 := abs_sub_abs_le_abs_sub (N * h * i) t
      rw [abs_mul, abs_of_nonneg hNh, abs_sub_comm (N * h * (i : ℝ))] at h1
      have h2 := mul_le_mul_of_nonneg_left hi1 hNh
      linarith
    rw [hscale _ h3, hscale _ h4]
  have hstep : free_step h n q s = free_profile (h * k / D) / D := by
    unfold free_step
    rw [hcast, ← hk, ← hD, hD, mul_div_mul_left _ _ hh.ne']
  have hclose : |h * k - (t - N * h * i)| ≤ h / 2 := by
    have e : h * k - (t - N * h * i) = h * j - t := by
      rw [hjk]
      ring
    rw [e]
    exact htj
  have hlip := free_profile_lip (h * k / D) ((t - N * h * i) / D)
  rw [hcopy, div_sub_div_same, abs_div, abs_of_pos hD0] at hlip
  rw [hstep, div_sub_div_same, abs_div, abs_of_pos hD0]
  have h1 : |free_profile (h * k / D) - free_profile (t / D)| ≤ Real.pi / 2 * (h / 2 / D) :=
    hlip.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hclose hD0.le)
      (by positivity))
  refine (div_le_div_of_nonneg_right h1 hD0.le).trans_eq ?_
  field_simp
  ring

/-- The integral of the rescaled profile on a window. -/
private lemma free_window_scale {D : ℝ} (hD : 0 < D) (c w r : ℝ) :
    ∫ s in (w - r)..(w + r), free_profile ((s - c) / D) / D =
      ∫ u in ((w - c) / D - r / D)..((w - c) / D + r / D), free_profile u := by
  have e : (fun s => free_profile ((s - c) / D) / D) =
      fun s => free_profile (D⁻¹ * s + -(c / D)) / D := by
    funext s
    congr 2
    ring
  have e1 : D⁻¹ * (w - r) + -(c / D) = (w - c) / D - r / D := by ring
  have e2 : D⁻¹ * (w + r) + -(c / D) = (w - c) / D + r / D := by ring
  rw [e, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_add free_profile (inv_ne_zero hD.ne'), inv_inv, smul_eq_mul,
    mul_div_cancel_left₀ _ hD.ne', e1, e2]

/-- A window at most half a period from the centre carries the mass of the profile, up to the
sampling error. -/
private lemma free_window_near {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (n : ℕ)
    (hN : 2 * (h * (n + 1)) + 2 * r ≤ N * h) (hN2 : h * (n + 1) + h / 2 ≤ N * h / 2)
    (q : ZMod N) {w : ℝ} (hw : |w - h * (q.val + 1 / 2)| ≤ N * h / 2) :
    |(∫ s in (w - r)..(w + r), free_step h n q s) -
        ∫ u in ((w - h * (q.val + 1 / 2)) / (h * (n + 1)) - r / (h * (n + 1)))..
          ((w - h * (q.val + 1 / 2)) / (h * (n + 1)) + r / (h * (n + 1))), free_profile u| ≤
      Real.pi * r * h / (2 * (h * (n + 1)) ^ 2) := by
  have hD0 : 0 < h * ((n : ℝ) + 1) := by positivity
  have hi : IntervalIntegrable (fun s => free_profile ((s - h * (q.val + 1 / 2)) / (h * (n + 1))) /
      (h * (n + 1))) volume (w - r) (w + r) := by
    have := free_profile_continuous
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← free_window_scale hD0, ← intervalIntegral.integral_sub
    (free_step_integrable hh n q _ _) hi, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.pi * h / (4 * (h * (n + 1)) ^ 2)) fun s hs => ?_).trans_eq ?_
  · rw [Set.uIoc_of_le (by linarith)] at hs
    refine free_step_near hh n hN hN2 q ?_
    have h1 : |s - w| ≤ r := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := abs_sub_le s w (h * (q.val + 1 / 2))
    linarith
  · have hn : (0 : ℝ) < n + 1 := by positivity
    rw [show w + r - (w - r) = 2 * r by ring, abs_of_pos (by positivity)]
    field_simp
    ring

/-- Every window has at most the mass of the centred window of the profile, and the window about the
centre of the square has at least that mass, both up to the sampling error. -/
private lemma free_window_bounds {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (n : ℕ)
    (hN : 2 * (h * (n + 1)) + 2 * r ≤ N * h) (hN2 : h * (n + 1) + h / 2 ≤ N * h / 2)
    (q : ZMod N) :
    (∀ w : ℝ, ∫ s in (w - r)..(w + r), free_step h n q s ≤
        cosMass (r / (h * (n + 1))) + Real.pi * r * h / (2 * (h * (n + 1)) ^ 2)) ∧
      cosMass (r / (h * (n + 1))) - Real.pi * r * h / (2 * (h * (n + 1)) ^ 2) ≤
        ∫ s in (h * (q.val + 1 / 2) - r)..(h * (q.val + 1 / 2) + r), free_step h n q s := by
  have hD0 : 0 < h * ((n : ℝ) + 1) := by positivity
  have hτ : 0 ≤ r / (h * ((n : ℝ) + 1)) := by positivity
  have hP : (0 : ℝ) < N * h := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    positivity
  set c : ℝ := h * (q.val + 1 / 2) with hc
  constructor
  · intro w
    set i : ℤ := round ((w - c) / (N * h)) with hi
    set w' : ℝ := w - i * (N * h) with hw'
    have hshift : ∫ s in (w - r)..(w + r), free_step h n q s =
        ∫ s in (w' - r)..(w' + r), free_step h n q s := by
      have e : (fun s => free_step h n q (s - i * (N * h))) = free_step h n q :=
        funext fun s => (free_step_periodic hh n q).sub_int_mul_eq i
      have h1 := intervalIntegral.integral_comp_sub_right (a := w - r) (b := w + r)
        (free_step h n q) (i * (N * h))
      rw [e] at h1
      rw [h1, hw']
      ring_nf
    have hw : |w' - c| ≤ N * h / 2 := by
      have h1 := abs_sub_round ((w - c) / (N * h))
      rw [← hi] at h1
      have e : w' - c = ((w - c) / (N * h) - i) * (N * h) := by
        rw [sub_mul, div_mul_cancel₀ _ hP.ne', hw']
        ring
      rw [e, abs_mul, abs_of_pos hP]
      exact (mul_le_mul_of_nonneg_right h1 hP.le).trans_eq (by ring)
    have h1 := (abs_sub_le_iff.1 (free_window_near hh hr n hN hN2 q hw)).1
    have h2 := free_window_le hτ ((w' - c) / (h * (n + 1)))
    rw [← hc] at h1
    rw [hshift]
    linarith
  · have hw : |c - c| ≤ N * h / 2 := by
      rw [sub_self, abs_zero]
      linarith
    have h1 := (abs_sub_le_iff.1 (free_window_near hh hr n hN hN2 q hw)).2
    rw [← hc, sub_self, zero_div, zero_sub, zero_add, free_window_centre hτ] at h1
    linarith

/-! ### The curve of the discrete ground state -/

/-- The periodic distance on a cycle is the modulus of the least representative. -/
private lemma free_cyclicDist (x y : ZMod N) : cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · simp

/-- The profile at the grid points is the cosine on the square and zero outside. -/
private lemma free_profile_grid (k : ℤ) (n : ℕ) :
    free_profile ((k : ℝ) / (n + 1)) =
      if k.natAbs ≤ n then Real.cos (Real.pi * k / (2 * (n + 1))) ^ 2 else 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have e : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  split_ifs with hk
  · have h1 : |(k : ℝ) / (n + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn, div_le_one hn, e]
      exact_mod_cast hk.trans n.le_succ
    rw [free_profile_inside h1]
    congr 2
    field_simp
  · refine free_profile_outside ?_
    rw [abs_div, abs_of_pos hn, one_le_div hn, e]
    exact_mod_cast Nat.succ_le_of_lt (not_le.1 hk)

/-- The density of the ground state is the product of the densities of the two coordinates. -/
private lemma free_density {h : ℝ} (hh : 0 < h) (p : Site N) (n : ℕ) (x : ℝ × ℝ) :
    ‖stepFun h (periodic fun y => (boxState p n y : ℂ)) x‖ ^ 2 =
      free_step h n p.1 x.1 * free_step h n p.2 x.2 := by
  have key : ∀ y : Site N, boxState p n y ^ 2 =
      free_profile (((y.1 - p.1).valMinAbs : ℝ) / (n + 1)) *
        free_profile (((y.2 - p.2).valMinAbs : ℝ) / (n + 1)) / ((n : ℝ) + 1) ^ 2 := by
    intro y
    have hmem : torusDist y p ≤ n ↔
        (y.1 - p.1).valMinAbs.natAbs ≤ n ∧ (y.2 - p.2).valMinAbs.natAbs ≤ n := by
      rw [torusDist, free_cyclicDist, free_cyclicDist, max_le_iff]
    rw [free_profile_grid, free_profile_grid, boxState]
    simp only [hmem]
    by_cases h1 : (y.1 - p.1).valMinAbs.natAbs ≤ n
    · by_cases h2 : (y.2 - p.2).valMinAbs.natAbs ≤ n
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, div_pow, mul_pow]
      · rw [ite_eq_right fun h => h2 h.2, ite_eq_right h2, mul_zero, zero_div,
          zero_pow two_ne_zero]
    · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1, zero_mul, zero_div, zero_pow two_ne_zero]
  simp only [stepFun, periodic, free_step]
  rw [norm_div, Complex.norm_real, Complex.norm_real, div_pow, Real.norm_eq_abs, sq_abs,
    Real.norm_of_nonneg hh.le, key]
  field_simp

/-- The mass of a square is the product of the masses of the two windows. -/
private lemma free_square {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (p : Site N) (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in Metric.closedBall z r, ‖stepFun h (periodic fun y => (boxState p n y : ℂ)) x‖ ^ 2 =
      (∫ s in (z.1 - r)..(z.1 + r), free_step h n p.1 s) *
        ∫ s in (z.2 - r)..(z.2 + r), free_step h n p.2 s := by
  have e : ∀ (f : ℝ → ℝ) (w : ℝ), ∫ s in Set.Icc (w - r) (w + r), f s =
      ∫ s in (w - r)..(w + r), f s := fun f w => by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  simp only [free_density hh]
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc,
    Measure.volume_eq_prod, setIntegral_prod_mul, e, e]

/-- The largest mass of a square for the discrete ground state lies between the squares of the two
window bounds. -/
private lemma free_boxMass {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (n : ℕ)
    (hN : 2 * (h * (n + 1)) + 2 * r ≤ N * h) (hN2 : h * (n + 1) + h / 2 ≤ N * h / 2) (p : Site N)
    {M e : ℝ} (he : 0 ≤ e)
    (hup : cosMass (r / (h * (n + 1))) + Real.pi * r * h / (2 * (h * (n + 1)) ^ 2) ≤ M + e)
    (hlow : M - e ≤ cosMass (r / (h * (n + 1))) - Real.pi * r * h / (2 * (h * (n + 1)) ^ 2))
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    |boxMass h (periodic fun y => (boxState p n y : ℂ)) r - M ^ 2| ≤ 2 * e + e ^ 2 := by
  have B1 := free_window_bounds hh hr n hN hN2 p.1
  have B2 := free_window_bounds hh hr n hN hN2 p.2
  have h0 : ∀ (q : ZMod N) (w : ℝ), 0 ≤ ∫ s in (w - r)..(w + r), free_step h n q s := fun q w =>
    intervalIntegral.integral_nonneg (by linarith) fun s _ => free_step_nonneg hh n q s
  have hsq : ∀ z : ℝ × ℝ, ∫ x in Metric.closedBall z r,
      ‖stepFun h (periodic fun y => (boxState p n y : ℂ)) x‖ ^ 2 ≤ (M + e) ^ 2 := by
    intro z
    rw [free_square hh hr, sq]
    exact mul_le_mul ((B1.1 _).trans hup) ((B2.1 _).trans hup) (h0 _ _) (add_nonneg hM0 he)
  have hbdd : BddAbove (Set.range fun z : ℝ × ℝ => ∫ x in Metric.closedBall z r,
      ‖stepFun h (periodic fun y => (boxState p n y : ℂ)) x‖ ^ 2) :=
    ⟨(M + e) ^ 2, Set.forall_mem_range.2 hsq⟩
  have hsup : boxMass h (periodic fun y => (boxState p n y : ℂ)) r ≤ (M + e) ^ 2 := ciSup_le hsq
  have hge : ∫ x in Metric.closedBall (h * (p.1.val + 1 / 2), h * (p.2.val + 1 / 2)) r,
      ‖stepFun h (periodic fun y => (boxState p n y : ℂ)) x‖ ^ 2 ≤
        boxMass h (periodic fun y => (boxState p n y : ℂ)) r := le_ciSup hbdd _
  rw [free_square hh hr] at hge
  have a1 := hlow.trans B1.2
  have a2 := hlow.trans B2.2
  have hMe : M * e ≤ e := mul_le_of_le_one_left he hM1
  rw [abs_sub_le_iff]
  refine ⟨by nlinarith, ?_⟩
  have hsup0 : 0 ≤ boxMass h (periodic fun y => (boxState p n y : ℂ)) r :=
    (mul_nonneg (h0 _ _) (h0 _ _)).trans hge
  rcases le_total e M with h1 | h1
  · have h2 : (M - e) * (M - e) ≤ boxMass h (periodic fun y => (boxState p n y : ℂ)) r :=
      (mul_le_mul a1 a2 (sub_nonneg.2 h1) (h0 _ _)).trans hge
    nlinarith [sq_nonneg e]
  · have h2 : M ^ 2 ≤ e := by
      rw [sq]
      exact (mul_le_of_le_one_left hM0 hM1).trans h1
    nlinarith [sq_nonneg e]

/-- The mass of the profile is Lipschitz with constant two on the nonnegative half line. -/
private lemma free_cosMass_lip {a b : ℝ} (hab : a ≤ b) : cosMass b - cosMass a ≤ 2 * (b - a) := by
  have e : ∀ τ, cosMass τ = min τ 1 + Real.sin (Real.pi * min τ 1) / Real.pi := fun τ => by
    unfold cosMass
    split_ifs with h
    · rw [min_eq_left h.le]
    · rw [min_eq_right (not_lt.1 h), mul_one, Real.sin_pi, zero_div, add_zero]
  have h1 : min b 1 - min a 1 ≤ b - a := by
    have := (abs_min_sub_min_le_max b 1 a 1).trans_eq
      (show max |b - a| |(1 : ℝ) - 1| = b - a by
        rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.2 hab), max_eq_left (sub_nonneg.2 hab)])
    exact (le_abs_self _).trans this
  have h0 : 0 ≤ min b 1 - min a 1 := sub_nonneg.2 (min_le_min_right _ hab)
  have h2 := Real.abs_sin_sub_sin_le (Real.pi * min b 1) (Real.pi * min a 1)
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg h0] at h2
  have h3 : (Real.sin (Real.pi * min b 1) - Real.sin (Real.pi * min a 1)) / Real.pi ≤
      min b 1 - min a 1 := by
    rw [div_le_iff₀' Real.pi_pos]
    exact (le_abs_self _).trans h2
  rw [sub_div] at h3
  rw [e, e]
  linarith

/-- The curve of the discrete ground state tends to the curve of the continuous one. -/
theorem boxState_curve {d r η : ℝ} (hd : 0 < d) (hr : 0 < r) (hη : 0 < η) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ (N : ℕ) [NeZero N] (p : Site N),
      2 * (r + d) + 1 ≤ N * h → |(torusCurve h fun x => (boxState p ⌊d / h⌋₊ x : ℂ)).fn r -
        cosMass (r / d) ^ 2| ≤ η := by
  set ε : ℝ := min 1 (η / 3) with hε
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  refine ⟨min (1 / 4) (d ^ 2 * ε / (4 * r)), lt_min (by norm_num) (by positivity), ?_⟩
  intro h hh hhle N _ p hNh
  have hh4 : h ≤ 1 / 4 := hhle.trans (min_le_left _ _)
  have hhε : h * (4 * r) ≤ d ^ 2 * ε :=
    (le_div_iff₀ (by positivity)).1 (hhle.trans (min_le_right _ _))
  set n : ℕ := ⌊d / h⌋₊ with hn
  set D : ℝ := h * (n + 1) with hD
  have hD0 : 0 < D := by positivity
  have hdD : d ≤ D := by
    have h1 := Nat.lt_floor_add_one (d / h)
    rw [← hn, div_lt_iff₀ hh, mul_comm] at h1
    exact h1.le
  have hDd : D ≤ d + h := by
    have h1 := Nat.floor_le (div_nonneg hd.le hh.le)
    rw [← hn, le_div_iff₀ hh] at h1
    rw [hD]
    linarith
  have hN : 2 * D + 2 * r ≤ N * h := by linarith
  have hN2 : D + h / 2 ≤ N * h / 2 := by linarith
  have hcard : 2 * n + 2 ≤ N := by
    have h1 : ((2 * n + 2 : ℕ) : ℝ) * h ≤ N * h := by
      have e : ((2 * n + 2 : ℕ) : ℝ) * h = 2 * D := by
        rw [hD]
        push_cast
        ring
      rw [e]
      linarith
    exact_mod_cast le_of_mul_le_mul_right h1 hh
  have hunit : ∑ y : Site N, ‖(boxState p n y : ℂ)‖ ^ 2 = 1 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (boxState_spec hh p hcard).2.1
  have hcurve : (torusCurve h fun x => (boxState p n x : ℂ)).fn r =
      boxMass h (periodic fun y => (boxState p n y : ℂ)) r := by
    rw [torusCurve_fn hh hunit hr.le, torusMass, min_eq_left (by linarith : r ≤ N * h / 2)]
  set e : ℝ := 4 * r * h / d ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have heε : e ≤ ε := by
    rw [he, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨-, hmono, h0, h1, -⟩ := cosMass_mono
  have hM0 : 0 ≤ cosMass (r / d) := h0 ▸ hmono (div_nonneg hr.le hd.le)
  have hM1 : cosMass (r / d) ≤ 1 :=
    (hmono (le_max_left (r / d) 1)).trans_eq (h1 _ (le_max_right _ _))
  have hle : r / D ≤ r / d := div_le_div_of_nonneg_left hr.le hd hdD
  have hdiff : r / d - r / D ≤ r * h / d ^ 2 := by
    have e1 : r / d - r / D = r * (D - d) / (d * D) := by
      field_simp
    rw [e1]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) hr.le) (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hdD hd.le)
  have hsample : Real.pi * r * h / (2 * D ^ 2) ≤ 2 * (r * h / d ^ 2) := by
    have h2 : Real.pi * r * h / (2 * D ^ 2) ≤ 4 * r * h / (2 * d ^ 2) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Real.pi_le_four hr.le) hh.le)
        (by positivity) (by gcongr)
    exact h2.trans_eq (by ring)
  have hee : e = 4 * (r * h / d ^ 2) := by
    rw [he]
    ring
  have hrh : 0 ≤ r * h / d ^ 2 := by positivity
  have hup : cosMass (r / D) + Real.pi * r * h / (2 * D ^ 2) ≤ cosMass (r / d) + e := by
    have h2 := hmono hle
    linarith
  have hlow : cosMass (r / d) - e ≤ cosMass (r / D) - Real.pi * r * h / (2 * D ^ 2) := by
    have h2 := free_cosMass_lip hle
    linarith
  rw [hcurve]
  refine (free_boxMass hh hr n hN hN2 p he0 hup hlow hM0 hM1).trans ?_
  have h2 : e ^ 2 ≤ e := by
    rw [sq]
    exact mul_le_of_le_one_left he0 (heε.trans (min_le_left _ _))
  have h3 : ε ≤ η / 3 := min_le_right _ _
  linarith

end AndersonEdge
