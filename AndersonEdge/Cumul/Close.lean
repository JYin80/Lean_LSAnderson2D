module

public import AndersonEdge.Cumul.Mesh
public import AndersonEdge.Cumul.Period
public import AndersonEdge.Profile.Main

/-!
# The cumulative count and the density

(74.2) [eq:cumulative]: the cumulative counts at one mesh on tori and on the plane are close to the
integral of the density, uniformly in the endpoint, with an error exponentially small in `√s`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- `F(v) = ∫_{-∞}^v ρ(t) dt`, §74 [pow:sec]. -/
def cumDensity (ρ : ℝ → ℝ) (v : ℝ) : ℝ≥0∞ := ∫⁻ x in Set.Iic v, ENNReal.ofReal (ρ x)

/-- `0 ≤ ρ ≤ 1/(4π)`, so that `F` is finite and moves by at most `Δ/(4π)` when the endpoint moves by
`Δ`, §74 [pow:sec]. -/
theorem cumDensity_shift {ρ : ℝ → ℝ} (hρ : IsEdgeDensity ρ) :
    (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1 / (4 * Real.pi)) ∧ (∀ v, cumDensity ρ v ≠ ∞) ∧
      ∀ v Δ : ℝ, 0 ≤ Δ →
        cumDensity ρ (v + Δ) ≤ cumDensity ρ v + ENNReal.ofReal (Δ / (4 * Real.pi)) := by
  obtain ⟨Z, Y, -, -, h⟩ := id hρ
  have hb : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1 / (4 * Real.pi) := fun x => by
    rw [h x]
    refine ⟨by positivity, mul_le_of_le_one_right (by positivity) ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  refine ⟨hb, fun v => (edgeDensity_cumulative hρ (Or.inl rfl) v).2, fun v Δ hΔ => ?_⟩
  have h1 : Set.Iic (v + Δ) ⊆ Set.Iic v ∪ Set.Ioc v (v + Δ) := fun x hx =>
    (le_or_gt x v).imp id fun h => ⟨h, hx⟩
  rw [cumDensity, cumDensity]
  refine (lintegral_mono_set h1).trans ((lintegral_union_le _ _ _).trans ?_)
  refine add_le_add_right ?_ _
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hb x).2).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left,
    ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]

/-- `λ ≤ e^{-2πs}` from `s ≤ c_λ`, §74 [pow:sec]. -/
private theorem close_lam_le {lam s : ℝ} (hl : 0 < lam) (hs : s ≤ edgeShift lam) :
    lam ≤ Real.exp (-(2 * Real.pi * s)) := by
  rw [edgeShift, invDisorder, Real.log_inv, Real.log_pow] at hs
  rw [← Real.log_le_iff_le_exp hl]
  have : 1 / (4 * Real.pi) * -(((2 : ℕ) : ℝ) * Real.log lam) =
      -(Real.log lam) / (2 * Real.pi) := by push_cast; field_simp; ring
  rw [this, le_div_iff₀ (by positivity)] at hs
  linarith

/-- A power of `R = e^t`. -/
private theorem close_exp_rpow (t p : ℝ) : Real.exp t ^ p = Real.exp (p * t) := by
  rw [← Real.exp_mul, mul_comm]

/-- The conditions on the parameters at `R = e^{√s}`, from `s ≤ c_λ`, that is `δ ≥ 0`: the mesh
condition `λ ≤ R^{-A}`, the side `λ⁻³ ≥ R² / λ`, and the thresholds, §74 [pow:sec]. -/
theorem edge_scales (A R₀ : ℝ) : ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ lam s : ℝ, 0 < lam → lam < 1 → s₀ ≤ s →
    s ≤ edgeShift lam →
      R₀ ≤ Real.exp (Real.sqrt s) ∧ lam ≤ Real.exp (Real.sqrt s) ^ (-A) ∧
      Real.exp (Real.sqrt s) ^ 2 / lam ≤ lam ^ (-3 : ℤ) ∧
      6 * s * Real.exp (Real.sqrt s) ^ (-8 : ℝ) ≤ 1 := by
  have hsq := Real.tendsto_sqrt_atTop
  have h1 : ∀ᶠ s in atTop, R₀ ≤ Real.exp (Real.sqrt s) :=
    (Real.tendsto_exp_atTop.comp hsq).eventually_ge_atTop R₀
  have h2 : ∀ᶠ s in atTop, A ≤ Real.sqrt s := hsq.eventually_ge_atTop A
  have h3 : ∀ᶠ s : ℝ in atTop, Real.sqrt s ^ (2 : ℝ) * Real.exp (-8 * Real.sqrt s) ≤ 1 / 6 :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 8 (by norm_num)).comp hsq).eventually
      (ge_mem_nhds (by norm_num))
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨max s₁ 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), fun lam s hl hl1 hs hsc => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hs₁ s ((le_max_left _ _).trans hs)
  have hs2 : 2 ≤ s := (le_max_right _ _).trans hs
  have hpi := Real.pi_gt_three
  have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt (by linarith)
  have hsl : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 (by linarith)
  have hle := close_lam_le hl hsc
  refine ⟨k1, ?_, ?_, ?_⟩
  · rw [close_exp_rpow]
    refine hle.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  · rw [div_le_iff₀ hl]
    have e1 : lam ^ (-3 : ℤ) * lam = (lam ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]; field_simp
    rw [e1, ← Real.exp_natCast_mul]
    have e2 : lam ^ 2 ≤ Real.exp (-((2 : ℕ) * Real.sqrt s)) := by
      have : lam ≤ Real.exp (-Real.sqrt s) := hle.trans (Real.exp_le_exp.2 (by nlinarith))
      calc lam ^ 2 ≤ Real.exp (-Real.sqrt s) ^ 2 := pow_le_pow_left₀ hl.le this 2
        _ = _ := by rw [← Real.exp_natCast_mul, mul_neg]
    rw [Real.exp_neg] at e2
    rw [le_inv_comm₀ (Real.exp_pos _) (by positivity)]
    exact e2
  · rw [close_exp_rpow]
    rw [Real.rpow_two, Real.sq_sqrt (by linarith)] at k3
    linarith

/-- `s R^{-1/5} ≤ 200 e^{-√s/10}` for `R = e^{√s}`, §74 [pow:sec]. -/
private theorem close_rate_one {s : ℝ} (hs : 1 ≤ s) :
    s * Real.exp (-(1 / 5) * Real.sqrt s) ≤ 200 * Real.exp (-(1 / 10 * Real.sqrt s)) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 1 / 10 * Real.sqrt s by positivity)
  have h2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
  have h3 : s ≤ 200 * Real.exp (1 / 10 * Real.sqrt s) := by
    nlinarith [Real.sqrt_nonneg s]
  calc s * Real.exp (-(1 / 5) * Real.sqrt s)
      ≤ 200 * Real.exp (1 / 10 * Real.sqrt s) * Real.exp (-(1 / 5) * Real.sqrt s) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show 1 / 10 * Real.sqrt s + -(1 / 5) * Real.sqrt s =
        -(1 / 10 * Real.sqrt s) by ring]

/-- The errors of the change of period and of the change of mesh at `R = e^{√s}` are exponentially
small in `√s`, §74 [pow:sec]. -/
theorem edge_rates {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧
    ∀ s h : ℝ, 1 ≤ s → 0 < h → h ≤ 1 →
      2 * (C * s * Real.exp (Real.sqrt s) ^ (-(1 / 5) : ℝ)) +
          8 * s ^ 2 * Real.exp (Real.sqrt s) ^ (-8 : ℝ) ≤ C' * Real.exp (-(c' * Real.sqrt s)) ∧
      2 * (C * (s * Real.exp (Real.sqrt s) ^ (-(3 / 5) : ℝ) + Real.exp (-(c * s)))) +
          C * (s * Real.exp (Real.sqrt s) ^ (-4 : ℝ) + s * h / Real.exp (Real.sqrt s) +
            Real.exp (-(c * s))) ≤ C' * Real.exp (-(c' * Real.sqrt s)) := by
  refine ⟨min (1 / 10) c, 1404 * C + 320000,
    lt_min (by norm_num) hc, by positivity, fun s h hs hh hh1 => ?_⟩
  set t := Real.sqrt s with ht
  have ht1 : 1 ≤ t := Real.one_le_sqrt.2 hs
  have hts : t ≤ s := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  set E := Real.exp (-(min (1 / 10) c * t)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have a0 : Real.exp (-(1 / 10 * t)) ≤ E := Real.exp_le_exp.2 (by
    have := min_le_left (1 / 10) c; nlinarith)
  have a1 : ∀ p : ℝ, p ≤ -(1 / 5) → s * Real.exp t ^ p ≤ 200 * E := fun p hp => by
    rw [close_exp_rpow]
    refine le_trans ?_ ((close_rate_one hs).trans (by gcongr))
    gcongr
  have a2 : Real.exp (-(c * s)) ≤ E := Real.exp_le_exp.2 (by
    have := min_le_right (1 / 10) c; nlinarith)
  have a3 : s ^ 2 * Real.exp t ^ (-8 : ℝ) ≤ 200 * 200 * E := by
    have h1 := a1 (-4) (by norm_num)
    have h2 : Real.exp t ^ (-8 : ℝ) = Real.exp t ^ (-4 : ℝ) * Real.exp t ^ (-4 : ℝ) := by
      rw [← Real.rpow_add (Real.exp_pos _)]; norm_num
    have h3 : E ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 < min (1 / 10) c := lt_min (by norm_num) hc
      nlinarith)
    have h4 : 0 ≤ s * Real.exp t ^ (-4 : ℝ) := by positivity
    calc s ^ 2 * Real.exp t ^ (-8 : ℝ)
        = (s * Real.exp t ^ (-4 : ℝ)) * (s * Real.exp t ^ (-4 : ℝ)) := by rw [h2]; ring
      _ ≤ (200 * E) * (200 * E) := by gcongr
      _ ≤ _ := by nlinarith
  have a4 : s * h / Real.exp t ≤ 200 * E := by
    refine le_trans ?_ (a1 (-1) (by norm_num))
    rw [Real.rpow_neg_one, div_eq_mul_inv]
    gcongr
    nlinarith
  have b1 := a1 (-(1 / 5)) le_rfl
  have b2 := a1 (-(3 / 5)) (by norm_num)
  have b3 := a1 (-4) (by norm_num)
  constructor
  · have k1 : C * s * Real.exp t ^ (-(1 / 5) : ℝ) ≤ C * (200 * E) := by
      rw [mul_assoc]; gcongr
    have k2 : 8 * s ^ 2 * Real.exp t ^ (-8 : ℝ) ≤ 8 * (200 * 200 * E) := by
      rw [mul_assoc]; gcongr
    have : 0 ≤ C * E := by positivity
    nlinarith
  · have k1 : C * (s * Real.exp t ^ (-(3 / 5) : ℝ) + Real.exp (-(c * s))) ≤
        C * (200 * E + E) := by gcongr
    have k2 : C * (s * Real.exp t ^ (-4 : ℝ) + s * h / Real.exp t + Real.exp (-(c * s))) ≤
        C * (200 * E + 200 * E + E) := by gcongr
    have : 0 ≤ C * E := by positivity
    nlinarith

/-- The two-sided comparison with the plane at every finer mesh `h'`, before (74.2)
[eq:cumulative]: the constants do not depend on `h'`. -/
theorem cumulative_sandwich : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ B : ℝ, 0 < B → ∃ s₀ : ℝ, 1 < s₀ ∧
    ∀ lam s : ℝ, 0 < lam → lam < 1 → s₀ ≤ s → s ≤ edgeShift lam → ∀ sg, IsEdgeSign sg →
    ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) → ∀ v : ℝ, |v - s| ≤ B → ∀ h' : ℝ, 0 < h' → h' ≤ lam →
      cumCount X sg lam v ≤
          cumCount Space.plane 1 h' (v + C * Real.exp (-(c * Real.sqrt s))) +
            ENNReal.ofReal (C * Real.exp (-(c * Real.sqrt s))) ∧
        cumCount Space.plane 1 h' (v - C * Real.exp (-(c * Real.sqrt s))) ≤
          cumCount X sg lam v + ENNReal.ofReal (C * Real.exp (-(c * Real.sqrt s))) := by
  obtain ⟨c₁, C₁, R₁, hc₁, hC₁, hR₁, hP⟩ := period_change
  obtain ⟨A, c₂, C₂, R₂, hA, hc₂, hC₂, hR₂, hM⟩ := mesh_change
  obtain ⟨c, C, hc, hC, hrate⟩ := edge_rates (c := min c₁ c₂) (C := max C₁ C₂) (lt_min hc₁ hc₂)
    (lt_max_of_lt_left hC₁)
  refine ⟨c, C, hc, hC, fun B hB => ?_⟩
  obtain ⟨s₀, hs₀, hsc⟩ := edge_scales A (max 32 (max R₁ R₂))
  -- The total shift is at most one for large `s`.
  have hsmall : ∀ᶠ s : ℝ in atTop, C * Real.exp (-(c * Real.sqrt s)) ≤ 1 := by
    have h1 : Tendsto (fun s : ℝ => C * Real.exp (-(c * Real.sqrt s))) atTop (𝓝 (C * 0)) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul C
      exact Real.tendsto_sqrt_atTop.const_mul_atTop hc
    rw [mul_zero] at h1
    exact h1.eventually (ge_mem_nhds one_pos)
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 hsmall
  refine ⟨max s₀ (max s₁ (B + 2)), hs₀.trans_le (le_max_left _ _), ?_⟩
  intro lam s hl hl1 hs hsl sg hsg X hX v hv h' hh' hhl
  have e0 := (le_max_left _ _).trans hs
  have e1 := hs₁ s (((le_max_left _ _).trans (le_max_right _ _)).trans hs)
  have e2 : B + 2 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  obtain ⟨k1, k2, k3, k4⟩ := hsc lam s hl hl1 e0 hsl
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨r1, r2⟩ := hrate s lam hs1 hl hl1.le
  set R := Real.exp (Real.sqrt s) with hR
  have kR : 32 ≤ R := (le_max_left _ _).trans k1
  have kR1 : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans k1
  have kR2 : R₂ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans k1
  have hR0 : 0 < R := by linarith
  obtain ⟨n, hn0, -, hn⟩ := exists_even_period (R := R) hl (by linarith)
  obtain ⟨n', hn0', -, hn'⟩ := exists_even_period (R := R) hh' (by linarith)
  have : NeZero n := ⟨hn0.ne'⟩
  have : NeZero n' := ⟨hn0'.ne'⟩
  have hn2 : |(n : ℝ) * lam - R| ≤ 2 * lam := hn.trans (by linarith)
  have hn2' : |(n' : ℝ) * h' - R| ≤ 2 * h' := hn'.trans (by linarith)
  have hv' := abs_le.1 hv
  -- The three shifts and the three errors.
  set a := C₁ * s * R ^ (-(1 / 5) : ℝ) with ha
  set b := 8 * s ^ 2 * R ^ (-8 : ℝ) with hb
  set d := C₁ * (s * R ^ (-(3 / 5) : ℝ) + Real.exp (-(c₁ * s))) with hd
  set e := C₂ * (s * R ^ (-4 : ℝ) + s * lam / R + Real.exp (-(c₂ * s))) with he
  set Q := C * Real.exp (-(c * Real.sqrt s)) with hQ
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hd0 : 0 ≤ d := by positivity
  have he0 : 0 ≤ e := by positivity
  have hs0 : 0 < s := by linarith
  have q1 : 2 * a + b ≤ Q := by
    refine le_trans ?_ r1
    have : a ≤ max C₁ C₂ * s * R ^ (-(1 / 5) : ℝ) := by rw [ha]; gcongr; exact le_max_left _ _
    linarith
  have x1 : Real.exp (-(c₁ * s)) ≤ Real.exp (-(min c₁ c₂ * s)) :=
    Real.exp_le_exp.2 (neg_le_neg (by gcongr; exact min_le_left _ _))
  have x2 : Real.exp (-(c₂ * s)) ≤ Real.exp (-(min c₁ c₂ * s)) :=
    Real.exp_le_exp.2 (neg_le_neg (by gcongr; exact min_le_right _ _))
  have q2 : 2 * d + e ≤ Q := by
    refine le_trans ?_ r2
    have y1 : d ≤ max C₁ C₂ * (s * R ^ (-(3 / 5) : ℝ) + Real.exp (-(min c₁ c₂ * s))) := by
      rw [hd]; gcongr; exact le_max_left _ _
    have y2 : e ≤ max C₁ C₂ * (s * R ^ (-4 : ℝ) + s * lam / R +
        Real.exp (-(min c₁ c₂ * s))) := by
      rw [he]; gcongr; exact le_max_right _ _
    linarith
  have hX' : X.SideGE (R ^ 2 / lam) := by
    cases X with
    | plane => exact trivial
    | torus l hl => exact k3.trans hX
  have mono : ∀ (Y : Space) {sg' h₀ : ℝ}, IsEdgeSign sg' → 0 < h₀ →
      Monotone (cumCount Y sg' h₀) := fun Y _ _ h1 h2 => (cumCount_mono Y h1 h2).1
  have hR8 : 6 * s * R ^ (-8 : ℝ) ≤ 1 := k4
  have hlR : lam ≤ R ^ (-A) := k2
  constructor
  · -- From the mesh `λ` to its period, to the period at `h'`, to the plane at `h'`.
    have p1 := (hP sg lam R s v hsg hl hl1.le kR1 hs1 (by linarith) (by linarith) X hX' n hn2).1
    have p2 := (hM R lam h' s (v + a) kR2 hh' hhl hlR hs1 hR8 (by linarith) (by linarith) n n'
      hn2 hn2').1
    have p3 := (hP 1 h' R s (v + a + b) (Or.inl rfl) hh' (by linarith) kR1 hs1 (by linarith)
      (by linarith) Space.plane trivial n' hn2').2
    refine p1.trans ((add_le_add_left (p2.trans (add_le_add_left p3 _)) _).trans ?_)
    rw [add_assoc, add_assoc, ← ENNReal.ofReal_add he0 hd0, ← ENNReal.ofReal_add hd0 (by linarith)]
    exact add_le_add (mono _ (Or.inl rfl) hh' (by linarith))
      (ENNReal.ofReal_le_ofReal (by linarith))
  · have p1 := (hP 1 h' R s (v - Q) (Or.inl rfl) hh' (by linarith) kR1 hs1 (by linarith)
      (by linarith) Space.plane trivial n' hn2').1
    have p2 := (hM R lam h' s (v - Q + a) kR2 hh' hhl hlR hs1 hR8 (by linarith) (by linarith) n n'
      hn2 hn2').2
    have p3 := (hP sg lam R s (v - Q + a + b) hsg hl hl1.le kR1 hs1 (by linarith) (by linarith)
      X hX' n hn2).2
    refine p1.trans ((add_le_add_left (p2.trans (add_le_add_left p3 _)) _).trans ?_)
    rw [add_assoc, add_assoc, ← ENNReal.ofReal_add he0 hd0, ← ENNReal.ofReal_add hd0 (by linarith)]
    exact add_le_add (mono _ hsg hl (by linarith)) (ENNReal.ofReal_le_ofReal (by linarith))

/-- (74.2) [eq:cumulative], for `s ≤ c_λ`, that is `δ ≥ 0`: on every torus of side at least `λ⁻³`,
odd sides included, and on the plane, for both signs, uniformly in the endpoint `v` with
`|v - s| ≤ B`. The rate `c` does not depend on `B`. -/
theorem cumulative_close : ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 0 < B → ∃ C s₀ : ℝ, 0 < C ∧ 1 < s₀ ∧
    ∀ ρ : ℝ → ℝ, IsEdgeDensity ρ → ∀ lam s : ℝ, 0 < lam → lam < 1 → s₀ ≤ s → s ≤ edgeShift lam →
    ∀ sg, IsEdgeSign sg → ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) → ∀ v : ℝ, |v - s| ≤ B →
      cumCount X sg lam v ≤
          cumDensity ρ v + ENNReal.ofReal (C * Real.exp (-(c * Real.sqrt s))) ∧
        cumDensity ρ v ≤
          cumCount X sg lam v + ENNReal.ofReal (C * Real.exp (-(c * Real.sqrt s))) := by
  obtain ⟨c, C, hc, hC, h⟩ := cumulative_sandwich
  refine ⟨c, hc, fun B hB => ?_⟩
  obtain ⟨s₀, hs₀, h⟩ := h B hB
  refine ⟨2 * C, s₀, by positivity, hs₀, ?_⟩
  intro ρ hρ lam s hl hl1 hs hsc sg hsg X hX v hv
  have h1 := h lam s hl hl1 hs hsc sg hsg X hX v hv
  set Q := C * Real.exp (-(c * Real.sqrt s)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hQ2 : 2 * C * Real.exp (-(c * Real.sqrt s)) = Q + Q := by rw [hQ]; ring
  obtain ⟨-, -, hsh⟩ := cumDensity_shift hρ
  have hpi : Q / (4 * Real.pi) ≤ Q := div_le_self hQ0 (by linarith [Real.pi_gt_three])
  have hev : ∀ᶠ h' in 𝓝[>] (0 : ℝ), 0 < h' ∧ h' ≤ lam := by
    filter_upwards [Ioc_mem_nhdsGT hl] with x hx using hx
  have l1 := (edgeDensity_cumulative hρ (Or.inl rfl : IsEdgeSign 1) (v + Q)).1
  have l2 := (edgeDensity_cumulative hρ (Or.inl rfl : IsEdgeSign 1) (v - Q)).1
  rw [hQ2, ENNReal.ofReal_add hQ0 hQ0]
  constructor
  · have k := ge_of_tendsto (l1.add_const (ENNReal.ofReal Q))
      (hev.mono fun h' hh => (h1 h' hh.1 hh.2).1)
    refine k.trans ?_
    rw [← add_assoc]
    exact add_le_add_left ((hsh v Q hQ0).trans (add_le_add_right
      (ENNReal.ofReal_le_ofReal hpi) _)) _
  · have k := le_of_tendsto l2 (hev.mono fun h' hh => (h1 h' hh.1 hh.2).2)
    have k2 := hsh (v - Q) Q hQ0
    rw [sub_add_cancel] at k2
    refine k2.trans ((add_le_add k (ENNReal.ofReal_le_ofReal hpi)).trans_eq (add_assoc _ _ _))

end AndersonEdge
