module

public import AndersonEdge.Action.Profile
public import AndersonEdge.Rare.Lower
public import AndersonEdge.Rare.Pairs

/-!
# The profile of the states

(5.8) [pt:shape] on tori with the set of all minimizers, and the bound on the radius at its end.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Vectors on the plane -/

/-- A vector is square summable if and only if the sum of the squares of its norms converges. -/
private theorem shape_memℓp {f : Plane → ℂ} : Memℓp f 2 ↔ Summable fun x => ‖f x‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- Membership in the square of radius `R`. -/
private theorem shape_cbox {R : ℕ} {p : Plane} : p ∈ cbox R ↔ planeDist p 0 ≤ R := by
  simp only [cbox, square, Finset.mem_product, Finset.mem_Ico, planeDist, Prod.fst_zero,
    Prod.snd_zero, sub_zero, max_le_iff]
  push_cast
  omega

/-- The triangle inequality for the integral of the square of a norm. -/
private theorem shape_minkowski {X : Type*} [MeasurableSpace X] {μ : Measure X} {F G : X → ℂ}
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : a + b ≤ c) (h1 : ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (a ^ 2))
    (h2 : ∫⁻ x, ‖G x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (b ^ 2)) :
    ∫⁻ x, ‖F x + G x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (c ^ 2) := by
  have key : ∀ H : X → ℂ, AEStronglyMeasurable H μ →
      ∫⁻ x, ‖H x‖ₑ ^ 2 ∂μ = eLpNorm H 2 μ ^ 2 := fun H hH => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hH,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hle : ∀ (H : X → ℂ) (t : ℝ), AEStronglyMeasurable H μ → 0 ≤ t →
      ∫⁻ x, ‖H x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (t ^ 2) →
      eLpNorm H 2 μ ≤ ENNReal.ofReal t := fun H t hH ht h => by
    rw [key H hH, ENNReal.ofReal_pow ht] at h
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h
  rw [ENNReal.ofReal_pow (by linarith)]
  refine (key _ (hF.add hG)).trans_le (pow_le_pow_left' ?_ 2)
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine (add_le_add (hle F a hF ha h1) (hle G b hG hb h2)).trans ?_
  rw [← ENNReal.ofReal_add ha hb]
  exact ENNReal.ofReal_le_ofReal hc

/-- The sum of the squares of the norms as an extended number. -/
private theorem shape_enorm {f : Plane → ℂ} (hf : Memℓp f 2) :
    ∑' x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (mass f) := by
  rw [mass, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (shape_memℓp.1 hf)]
  refine tsum_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The triangle inequality for the distance to the set of minimizers in (5.8) [pt:shape]. -/
private theorem shape_near_add {h₀ τ₀ h a b c : ℝ} (hτ₀ : 0 < τ₀) (hh : 0 < h) {f g : Plane → ℂ}
    (hf : Memℓp f 2) (hg : Memℓp g 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c)
    (hd : mass (fun x => g x - f x) ≤ b ^ 2) (hn : NearSet h₀ τ₀ h a f) :
    NearSet h₀ τ₀ h c g := by
  have hgf : Memℓp (fun x => g x - f x) 2 := hg.sub hf
  unfold NearSet at hn ⊢
  split_ifs at hn ⊢ with h0
  · obtain ⟨w, w₁, w₂, hw, hw'⟩ := hn
    refine ⟨w, w₁, w₂, hw, ?_⟩
    obtain ⟨s1, -, s2, -⟩ := step_integrals hh hgf
    have m1 : MemLp (fun x => stepFun h f x - Real.sqrt τ₀ • w (Real.sqrt τ₀ • x)) 2 :=
      (step_integrals hh hf).1.sub
        ((memH_dilate hw.1 (Real.sqrt_pos.2 hτ₀)).1.const_smul (Real.sqrt τ₀))
    have e1 : ∫⁻ x, ‖stepFun h (fun x => g x - f x) x‖ₑ ^ 2 ≤ ENNReal.ofReal (b ^ 2) := by
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hd)
      rw [← s2, cMass, ofReal_integral_eq_lintegral_ofReal (s1.integrable_norm_pow two_ne_zero)
        (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine le_of_eq_of_le (lintegral_congr fun x => ?_)
      (shape_minkowski m1.aestronglyMeasurable s1.aestronglyMeasurable ha hb hc hw' e1)
    congr 2
    simp only [stepFun]
    ring
  · obtain ⟨p, hp, hm, hp'⟩ := hn
    refine ⟨p, hp, hm, ?_⟩
    have e1 : ∑' x, ‖g x - f x‖ₑ ^ 2 ≤ ENNReal.ofReal (b ^ 2) :=
      (shape_enorm hgf).trans_le (ENNReal.ofReal_le_ofReal hd)
    rw [← lintegral_count] at hp' e1 ⊢
    refine le_of_eq_of_le (lintegral_congr fun x => ?_)
      (shape_minkowski (measurable_of_countable _).aestronglyMeasurable
        (measurable_of_countable _).aestronglyMeasurable ha hb hc hp' e1)
    rw [sub_add_sub_cancel']

/-! ### A cutoff of an eigenvector -/

/-- Summation by parts in the direction `e` for a cutoff `χ` of slope `θ`: the commutator term of
the localization in §5.5 [ext:4.5]. -/
private theorem shape_commutator {ψ : Plane → ℂ} (hψ : Summable fun x => ‖ψ x‖ ^ 2) {χ : Plane → ℝ}
    {D : Finset Plane} (hD : ∀ x ∉ D, χ x = 0) {θ : ℝ} (e : Plane)
    (hθ : ∀ x, |χ (x + e) - χ x| ≤ θ) :
    Summable (fun x => χ x * (χ x - χ (x + e)) * (star (ψ x) * ψ (x + e)).re) ∧
      Summable (fun x => χ x * (χ x - χ (x - e)) * (star (ψ x) * ψ (x - e)).re) ∧
      (∑' x, χ x * (χ x - χ (x + e)) * (star (ψ x) * ψ (x + e)).re) +
        (∑' x, χ x * (χ x - χ (x - e)) * (star (ψ x) * ψ (x - e)).re) ≤ θ ^ 2 * mass ψ := by
  have s1 : Summable fun x => χ x * (χ x - χ (x + e)) * (star (ψ x) * ψ (x + e)).re :=
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hD x hx]
  have s2 : Summable fun x => χ x * (χ x - χ (x - e)) * (star (ψ x) * ψ (x - e)).re :=
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hD x hx]
  have hre : ∀ x, (star (ψ (x + e)) * ψ x).re = (star (ψ x) * ψ (x + e)).re := fun x => by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hf : ∀ x, χ (x + e) * (χ (x + e) - χ (x + e - e)) * (star (ψ (x + e)) * ψ (x + e - e)).re =
      χ (x + e) * (χ (x + e) - χ x) * (star (ψ x) * ψ (x + e)).re := fun x => by
    rw [add_sub_cancel_right, hre]
  have e2 : ∑' x, χ x * (χ x - χ (x - e)) * (star (ψ x) * ψ (x - e)).re =
      ∑' x, χ (x + e) * (χ (x + e) - χ x) * (star (ψ x) * ψ (x + e)).re := by
    rw [← (Equiv.addRight e).tsum_eq]
    exact tsum_congr hf
  have s2' : Summable fun x => χ (x + e) * (χ (x + e) - χ x) * (star (ψ x) * ψ (x + e)).re :=
    ((Equiv.addRight e).summable_iff.2 s2).congr hf
  have sψ : Summable fun x => ‖ψ (x + e)‖ ^ 2 := hψ.comp_injective (add_left_injective e)
  have mψ : ∑' x, ‖ψ (x + e)‖ ^ 2 = mass ψ := (Equiv.addRight e).tsum_eq fun x => ‖ψ x‖ ^ 2
  refine ⟨s1, s2, ?_⟩
  rw [e2, ← s1.tsum_add s2']
  have h3 : ∑' x, θ ^ 2 * (1 / 2 * (‖ψ x‖ ^ 2 + ‖ψ (x + e)‖ ^ 2)) = θ ^ 2 * mass ψ := by
    rw [tsum_mul_left, tsum_mul_left, hψ.tsum_add sψ, mψ, mass]
    ring
  rw [← h3]
  refine (s1.add s2').tsum_le_tsum (fun x => ?_) (((hψ.add sψ).mul_left _).mul_left _)
  have h4 : (star (ψ x) * ψ (x + e)).re ≤ 1 / 2 * (‖ψ x‖ ^ 2 + ‖ψ (x + e)‖ ^ 2) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖ψ x‖ - ‖ψ (x + e)‖)]
  have h5 : (χ (x + e) - χ x) ^ 2 ≤ θ ^ 2 := sq_le_sq' (abs_le.1 (hθ x)).1 (abs_le.1 (hθ x)).2
  calc _ = (χ (x + e) - χ x) ^ 2 * (star (ψ x) * ψ (x + e)).re := by ring
    _ ≤ (χ (x + e) - χ x) ^ 2 * (1 / 2 * (‖ψ x‖ ^ 2 + ‖ψ (x + e)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)

/-- The form of `K_h`, (3.1) [gauge:units], at the cutoff `χ ψ` of a vector that solves the
eigenvalue equation on the support of `χ`, §5.5 [ext:4.5]. -/
private theorem shape_cut_form {lam h E θ : ℝ} {ω : Plane → ℝ} {ψ : Plane → ℂ}
    (hψ : Summable fun x => ‖ψ x‖ ^ 2) {χ : Plane → ℝ} {D : Finset Plane} (hD : ∀ x ∉ D, χ x = 0)
    (heq : ∀ x ∈ D, planeApply (invDisorder lam) ω ψ x = (E : ℂ) * ψ x)
    (h1 : ∀ x, |χ (x + (1, 0)) - χ x| ≤ θ) (h2 : ∀ x, |χ (x + (0, 1)) - χ x| ≤ θ) :
    localForm lam h ω (fun x => (χ x : ℂ) * ψ x) ≤
      (h ^ 2)⁻¹ * ((shiftedEdge lam - E) * mass (fun x => (χ x : ℂ) * ψ x) +
        2 * θ ^ 2 * mass ψ) := by
  obtain ⟨a1, a2, a3⟩ := shape_commutator hψ hD (1, 0) h1
  obtain ⟨b1, b2, b3⟩ := shape_commutator hψ hD (0, 1) h2
  have sm : Summable fun x => ‖(χ x : ℂ) * ψ x‖ ^ 2 :=
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hD x hx]
  have hs : Summable fun x => star ((χ x : ℂ) * ψ x) * ((shiftedEdge lam : ℂ) * ((χ x : ℂ) * ψ x) -
      planeApply (invDisorder lam) ω (fun x => (χ x : ℂ) * ψ x) x) :=
    summable_of_ne_finset_zero (s := D) fun x hx => by simp [hD x hx]
  have pt : ∀ x, (star ((χ x : ℂ) * ψ x) * ((shiftedEdge lam : ℂ) * ((χ x : ℂ) * ψ x) -
      planeApply (invDisorder lam) ω (fun x => (χ x : ℂ) * ψ x) x)).re =
      (shiftedEdge lam - E) * ‖(χ x : ℂ) * ψ x‖ ^ 2 +
        (χ x * (χ x - χ (x + (1, 0))) * (star (ψ x) * ψ (x + (1, 0))).re +
          χ x * (χ x - χ (x - (1, 0))) * (star (ψ x) * ψ (x - (1, 0))).re) +
        (χ x * (χ x - χ (x + (0, 1))) * (star (ψ x) * ψ (x + (0, 1))).re +
          χ x * (χ x - χ (x - (0, 1))) * (star (ψ x) * ψ (x - (0, 1))).re) := by
    intro x
    by_cases hx : x ∈ D
    · have h3 := heq x hx
      have hr := congrArg Complex.re h3
      have hi := congrArg Complex.im h3
      simp only [planeApply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] at hr hi
      simp only [planeApply, Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
        Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (-(χ x ^ 2 * (ψ x).re)) * hr + (-(χ x ^ 2 * (ψ x).im)) * hi
    · simp [hD x hx]
  have hform : (∑' x, star ((χ x : ℂ) * ψ x) * ((shiftedEdge lam : ℂ) * ((χ x : ℂ) * ψ x) -
      planeApply (invDisorder lam) ω (fun x => (χ x : ℂ) * ψ x) x)).re ≤
      (shiftedEdge lam - E) * mass (fun x => (χ x : ℂ) * ψ x) + 2 * θ ^ 2 * mass ψ := by
    rw [Complex.re_tsum hs, tsum_congr pt, ((sm.mul_left _).add (a1.add a2)).tsum_add (b1.add b2),
      (sm.mul_left _).tsum_add (a1.add a2), a1.tsum_add a2, b1.tsum_add b2, tsum_mul_left, mass]
    linarith
  exact mul_le_mul_of_nonneg_left hform (inv_nonneg.2 (sq_nonneg h))

/-- The cutoff that is one on the ball of radius `ρ` and zero off the ball of radius `2ρ`. -/
private theorem shape_cutoff {ρ : ℕ} (hρ : 1 ≤ ρ) : ∃ χ : Plane → ℝ, (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
    (∀ y, planeDist y 0 ≤ ρ → χ y = 1) ∧ (∀ y, 2 * ρ ≤ planeDist y 0 → χ y = 0) ∧
    (∀ y, |χ (y + (1, 0)) - χ y| ≤ (ρ : ℝ)⁻¹) ∧ ∀ y, |χ (y + (0, 1)) - χ y| ≤ (ρ : ℝ)⁻¹ := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n : ℕ => max 0 (min 1 (2 - (n : ℝ) / ρ)) := ⟨_, rfl⟩
  have hstep : ∀ m n : ℕ, m ≤ n + 1 → n ≤ m + 1 → |u m - u n| ≤ (ρ : ℝ)⁻¹ := by
    intro m n h1 h2
    have h3 : |(2 - (m : ℝ) / ρ) - (2 - (n : ℝ) / ρ)| ≤ (ρ : ℝ)⁻¹ := by
      have h4 : |(m : ℝ) - n| ≤ 1 := by
        rw [abs_le]
        constructor
        · have : (n : ℝ) ≤ m + 1 := by exact_mod_cast h2
          linarith
        · have : (m : ℝ) ≤ n + 1 := by exact_mod_cast h1
          linarith
      rw [show (2 - (m : ℝ) / ρ) - (2 - (n : ℝ) / ρ) = -(((m : ℝ) - n) / ρ) by ring, abs_neg,
        abs_div, abs_of_pos hρ0, ← one_div]
      exact div_le_div_of_nonneg_right h4 hρ0.le
    rw [hu]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (inv_pos.2 hρ0).le ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero]
    exact max_le (inv_pos.2 hρ0).le h3
  refine ⟨fun y => u (planeDist y 0), fun y => ?_, fun y hy => ?_, fun y hy => ?_, fun y => ?_,
    fun y => ?_⟩
  · rw [hu]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · have h1 : (planeDist y 0 : ℝ) / ρ ≤ 1 := by
      rw [div_le_one hρ0]
      exact_mod_cast hy
    rw [hu]
    dsimp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have h1 : 2 ≤ (planeDist y 0 : ℝ) / ρ := by
      rw [le_div_iff₀ hρ0]
      exact_mod_cast hy
    rw [hu]
    dsimp only
    rw [max_eq_left]
    exact (min_le_right _ _).trans (by linarith)
  · refine hstep _ _ ?_ ?_ <;>
      simp only [planeDist, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> omega
  · refine hstep _ _ ?_ ?_ <;>
      simp only [planeDist, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> omega

/-! ### The action of the cut vector -/

/-- A multiplier with `|Y| ≤ ζ` on `D` keeps at least `e^{-2ζ}` of the mass, (3.2) [gauge:close]. -/
private theorem shape_mass_gauge {D : Finset Plane} {ζ : ℝ} {Y : Plane → ℝ}
    (hY : ∀ x ∈ D, |Y x| ≤ ζ) {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0) :
    Real.exp (-(2 * ζ)) * mass v ≤ mass (gaugeMul Y v) := by
  rw [mass, mass, tsum_eq_sum (s := D) fun x hx => by simp [hv x hx],
    tsum_eq_sum (s := D) fun x hx => by simp [gaugeMul, hv x hx], Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h2 : Real.exp (-(2 * ζ)) ≤ Real.exp (Y x) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith [(abs_le.1 (hY x hx)).1]
  rw [gaugeMul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- A multiplier with `|Y| ≤ ζ ≤ 1` moves a vector by at most `2ζ` times its norm. -/
private theorem shape_gauge_dist {D : Finset Plane} {ζ : ℝ} (hζ' : ζ ≤ 1)
    {Y : Plane → ℝ} (hY : ∀ x ∈ D, |Y x| ≤ ζ) {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0) :
    mass (fun x => v x - gaugeMul Y v x) ≤ (2 * ζ) ^ 2 * mass v := by
  rw [mass, mass, tsum_eq_sum (s := D) fun x hx => by simp [gaugeMul, hv x hx],
    tsum_eq_sum (s := D) fun x hx => by simp [hv x hx], Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h1 := Real.abs_exp_sub_one_le ((hY x hx).trans hζ')
  have h2 : |Real.exp (Y x) - 1| ≤ 2 * ζ := by linarith [hY x hx]
  have h3 : v x - gaugeMul Y v x = -(((Real.exp (Y x) - 1 : ℝ) : ℂ) * v x) := by
    rw [gaugeMul]
    push_cast
    ring
  rw [h3, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h2 2) (sq_nonneg _)

/-- The numbers of §5.5 [ext:4.5]: the upper bound of the form at the cut vector and (5.6)
[pt:charge] at `r² = 2I + a` give the action at most `I + a`. The masses before and after the gauge
are `m` and `M`. -/
private theorem shape_level {I a r τ₀ τ ζ b m M d Q u : ℝ} (hI : 0 < I) (ha : 0 < a)
    (hr2 : r ^ 2 = 2 * I + a) (hu : u * (2 * I + a) = a) (hτ₀ : 0 < τ₀) (hτ : τ₀ / 2 ≤ τ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 16) (hζ2 : 32 * (1 + τ₀) * ζ ≤ u * τ₀) (hb : 1 ≤ b)
    (hbu : 8 ≤ 25 * τ₀ * u * b ^ 2) (hm : 7 / 10 ≤ m) (hM : Real.exp (-(2 * ζ)) * m ≤ M)
    (hM' : Real.exp (-(2 * ζ)) * M ≤ m) (hd : 0 ≤ d) (hQ : 0 ≤ Q)
    (h : (1 - ζ) * d - ζ * M - r * Real.exp (2 * ζ) * Real.sqrt Q ≤ -(τ * m) + 1 / (242 * b ^ 2)) :
    (τ * M + d) ^ 2 ≤ 2 * Q * (I + a) := by
  have hu0 : 0 < u := by
    by_contra hn
    nlinarith
  have hu1 : u < 1 := by
    by_contra hn
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-(2 * ζ)) := ⟨_, rfl⟩
  have hq1 : 1 - 2 * ζ ≤ q := by
    rw [hq]
    linarith [Real.add_one_le_exp (-(2 * ζ))]
  have hqE : q * Real.exp (2 * ζ) = 1 := by
    rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← hq] at hM hM'
  have hq0 : 0 < q := by linarith
  have hM0 : 3 / 5 ≤ M := by nlinarith
  have hτ0 : 0 < τ := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = τ * M + d := ⟨_, rfl⟩
  have hXM : τ₀ / 2 * M ≤ X := by
    rw [hX]
    nlinarith
  have hX0 : 0 < X := by nlinarith
  -- the errors in terms of `X`
  have e1 : ζ * M + 2 * ζ * X ≤ u / 16 * X := by
    have h1 : 32 * (1 + τ₀) * ζ * X ≤ u * τ₀ * X := mul_le_mul_of_nonneg_right hζ2 hX0.le
    have h2 := mul_le_mul_of_nonneg_left hXM (show 0 ≤ 32 * ζ by linarith)
    have h3 : τ₀ * (ζ * M + 2 * ζ * X) ≤ τ₀ * (u / 16 * X) := by linarith
    exact le_of_mul_le_mul_left h3 hτ₀
  have e2 : 1 / (242 * b ^ 2) ≤ u / 16 * X := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 3 / 10 * τ₀ ≤ X := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u * b ^ 2 by positivity)
    linarith
  have h1 : (1 - u / 8) * X ≤ r * Real.exp (2 * ζ) * Real.sqrt Q := by
    have h2 : τ * (q * M) ≤ τ * m := mul_le_mul_of_nonneg_left hM' hτ0.le
    have h3 : (1 - 2 * ζ) * (τ * M) ≤ q * (τ * M) := mul_le_mul_of_nonneg_right hq1 (by positivity)
    have h4 : 0 ≤ ζ * d := by positivity
    have h5 : (1 - 2 * ζ) * X = (1 - 2 * ζ) * (τ * M) + (1 - 2 * ζ) * d := by rw [hX]; ring
    linarith
  have h2 : (1 - u / 8) ^ 2 * X ≤ r * Real.sqrt Q := by
    have h3 : 2 * ζ ≤ u / 8 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h1 hq0.le
    have h5 : q * (r * Real.exp (2 * ζ) * Real.sqrt Q) = r * Real.sqrt Q := by
      linear_combination r * Real.sqrt Q * hqE
    rw [h5] at h4
    refine le_trans ?_ h4
    have h6 : 0 ≤ (1 - u / 8) * X := mul_nonneg (by linarith) hX0.le
    calc (1 - u / 8) ^ 2 * X = (1 - u / 8) * ((1 - u / 8) * X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h6
  have h3 : ((1 - u / 8) ^ 2 * X) ^ 2 ≤ (2 * I + a) * Q := by
    rw [← hr2]
    refine (pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hQ]
  have h4 : 1 ≤ (1 + u) * (1 - u / 8) ^ 4 := by
    have h5 : 1 - u / 2 ≤ (1 - u / 8) ^ 4 := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(u / 8) by linarith) 4
      push_cast at this
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + u by linarith)
    nlinarith
  rw [← hX]
  calc X ^ 2 = 1 * X ^ 2 := (one_mul _).symm
    _ ≤ (1 + u) * (1 - u / 8) ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg X)
    _ = (1 + u) * ((1 - u / 8) ^ 2 * X) ^ 2 := by ring
    _ ≤ (1 + u) * ((2 * I + a) * Q) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = 2 * Q * (I + a) := by linear_combination Q * hu

/-- The normalization `f / √M` of a vector of finite support, with the quotient (5.3) [pt:action]
written without division by the mass. -/
private theorem shape_normalize {h τ A : ℝ} (hτ : 0 < τ) {D : Finset Plane}
    {g : Plane → ℂ} (hg : ∀ x ∉ D, g x = 0) (hM : 0 < mass g)
    (hA : (τ * mass g + kinetic h g) ^ 2 ≤ 2 * meshQuart h g * A) :
    ∃ f : Plane → ℂ, IsUnitVec f ∧ meshAction h τ f ≤ A ∧
      mass (fun x => g x - f x) ≤ (1 - mass g) ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Real.sqrt (mass g))⁻¹ := ⟨_, rfl⟩
  have hs : 0 < Real.sqrt (mass g) := Real.sqrt_pos.2 hM
  have hs2 : Real.sqrt (mass g) ^ 2 = mass g := Real.sq_sqrt hM.le
  have hc0 : 0 < c := by
    rw [hc]
    exact inv_pos.2 hs
  have hcM : c ^ 2 * mass g = 1 := by
    rw [hc, inv_pow, hs2, inv_mul_cancel₀ hM.ne']
  have hn : ∀ z : ℂ, ‖(c : ℂ) * z‖ = c * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have m1 : mass (fun x => (c : ℂ) * g x) = c ^ 2 * mass g := by
    rw [mass, mass, ← tsum_mul_left]
    exact tsum_congr fun x => by rw [hn, mul_pow]
  have m2 : kinetic h (fun x => (c : ℂ) * g x) = c ^ 2 * kinetic h g := by
    rw [kinetic, kinetic, mul_left_comm, ← tsum_mul_left (a := c ^ 2)]
    refine congrArg _ (tsum_congr fun x => ?_)
    rw [← mul_sub, ← mul_sub, hn, hn]
    ring
  have m3 : meshQuart h (fun x => (c : ℂ) * g x) = c ^ 4 * meshQuart h g := by
    rw [meshQuart, meshQuart, mul_left_comm, ← tsum_mul_left (a := c ^ 4)]
    exact congrArg _ (tsum_congr fun x => by rw [hn, mul_pow])
  have hd0 : 0 ≤ kinetic h g :=
    mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (tsum_nonneg fun _ => by positivity)
  have hQ0 : 0 ≤ meshQuart h g :=
    mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (tsum_nonneg fun _ => by positivity)
  have hQ : 0 < meshQuart h g := by
    refine hQ0.lt_of_ne fun h0 => ?_
    rw [← h0] at hA
    have : 0 < (τ * mass g + kinetic h g) ^ 2 := by positivity
    linarith
  refine ⟨fun x => (c : ℂ) * g x, ⟨shape_memℓp.2 (summable_of_ne_finset_zero (s := D)
    fun x hx => by simp [hg x hx]), ?_⟩, ?_, ?_⟩
  · exact m1.trans hcM
  · rw [meshAction, m2, m3, div_le_iff₀ (by positivity)]
    have h1 : τ + c ^ 2 * kinetic h g = c ^ 2 * (τ * mass g + kinetic h g) := by
      linear_combination -τ * hcM
    rw [h1, mul_pow]
    refine (mul_le_mul_of_nonneg_left hA (sq_nonneg (c ^ 2))).trans_eq ?_
    ring
  · have h1 : mass (fun x => g x - (c : ℂ) * g x) = (1 - c) ^ 2 * mass g := by
      rw [mass, mass, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      have h2 : g x - (c : ℂ) * g x = ((1 - c : ℝ) : ℂ) * g x := by
        push_cast
        ring
      rw [h2, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    have h3 : (1 - c) ^ 2 * mass g = (1 - Real.sqrt (mass g)) ^ 2 := by
      have h4 : c * Real.sqrt (mass g) = 1 := by rw [hc, inv_mul_cancel₀ hs.ne']
      rw [← hs2, ← mul_pow, sub_mul, h4, one_mul, ← sq_abs (Real.sqrt (mass g) - 1), abs_sub_comm,
        sq_abs]
      rw [Real.sqrt_sq hs.le]
    rw [h1, h3, sq_le_sq]
    have h5 : 1 - mass g = (1 - Real.sqrt (mass g)) * (1 + Real.sqrt (mass g)) := by
      linear_combination hs2
    rw [h5, abs_mul, abs_of_pos (show 0 < 1 + Real.sqrt (mass g) by linarith)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

/-- The numbers of the scale `L = ⌈1/h⌉`. -/
private theorem shape_len {lam s : ℝ} (hh : 0 < lam * Real.sqrt s) (hh' : lam * Real.sqrt s ≤ 1) :
    1 ≤ scaleLen lam s ∧ 1 ≤ scaleLen lam s * (lam * Real.sqrt s) ∧
      scaleLen lam s * (lam * Real.sqrt s) ≤ 2 := by
  have h1 : 1 / (lam * Real.sqrt s) ≤ (scaleLen lam s : ℝ) := Nat.le_ceil _
  have h2 : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨Nat.one_le_ceil_iff.2 (by positivity), (div_le_iff₀ hh).1 h1, ?_⟩
  have h3 := mul_le_mul_of_nonneg_right h2.le hh.le
  rw [add_mul, one_div, inv_mul_cancel₀ hh.ne'] at h3
  linarith

/-- The mass of the cut vector and its distance to the vector, §5.5 [ext:4.5]. -/
private theorem shape_cut_mass {ψ : Plane → ℂ} (hψ : IsUnitVec ψ) {χ : Plane → ℝ} {ρ : ℕ}
    (h01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (h1 : ∀ y, planeDist y 0 ≤ ρ → χ y = 1) :
    planeBlock ψ 0 ρ ^ 2 ≤ mass (fun x => (χ x : ℂ) * ψ x) ∧
      mass (fun x => (χ x : ℂ) * ψ x) ≤ 1 ∧
      mass (fun x => ψ x - (χ x : ℂ) * ψ x) ≤ 1 - planeBlock ψ 0 ρ ^ 2 := by
  have hs := shape_memℓp.1 hψ.1
  have h0 : ∀ y : Plane, 0 ≤ if planeDist y 0 ≤ ρ then ‖ψ y‖ ^ 2 else 0 := fun y => by
    split_ifs <;> positivity
  have hb : planeBlock ψ 0 ρ ^ 2 = ∑' y, if planeDist y 0 ≤ ρ then ‖ψ y‖ ^ 2 else 0 := by
    rw [planeBlock, Real.sq_sqrt (tsum_nonneg h0)]
  have sb : Summable fun y : Plane => if planeDist y 0 ≤ ρ then ‖ψ y‖ ^ 2 else 0 :=
    hs.of_nonneg_of_le h0 fun y => by split_ifs <;> simp
  have hn : ∀ x, ‖(χ x : ℂ) * ψ x‖ ^ 2 = χ x ^ 2 * ‖ψ x‖ ^ 2 := fun x => by
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hn' : ∀ x, ‖ψ x - (χ x : ℂ) * ψ x‖ ^ 2 = (1 - χ x) ^ 2 * ‖ψ x‖ ^ 2 := fun x => by
    rw [show ψ x - (χ x : ℂ) * ψ x = ((1 - χ x : ℝ) : ℂ) * ψ x by push_cast; ring, norm_mul,
      Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hle : ∀ x, ‖(χ x : ℂ) * ψ x‖ ^ 2 ≤ ‖ψ x‖ ^ 2 := fun x => by
    rw [hn]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (h01 x).1 (h01 x).2)
  have sv : Summable fun x => ‖(χ x : ℂ) * ψ x‖ ^ 2 :=
    hs.of_nonneg_of_le (fun _ => sq_nonneg _) hle
  have hle' : ∀ x, ‖ψ x - (χ x : ℂ) * ψ x‖ ^ 2 ≤
      ‖ψ x‖ ^ 2 - if planeDist x 0 ≤ ρ then ‖ψ x‖ ^ 2 else 0 := fun x => by
    rw [hn']
    split_ifs with hx
    · simp [h1 x hx]
    · rw [sub_zero]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (by linarith [(h01 x).2]) (by linarith [(h01 x).1]))
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]
    refine sb.tsum_le_tsum (fun x => ?_) sv
    rw [hn]
    split_ifs with hx
    · rw [h1 x hx, one_pow, one_mul]
    · positivity
  · exact (sv.tsum_le_tsum hle hs).trans_eq hψ.2
  · rw [hb, ← hψ.2, ← hs.tsum_sub sb]
    exact ((hs.sub sb).of_nonneg_of_le (fun _ => sq_nonneg _) hle').tsum_le_tsum hle' (hs.sub sb)

/-- The commutator term of the cut vector on the mesh `h`, for a cutoff of slope `1 / (22BL)` with
`hL ≥ 1`, §5.5 [ext:4.5]. -/
private theorem shape_slope {h m τ e : ℝ} (hh : 0 < h) {B L : ℕ} (hB : 1 ≤ B) (hL : 1 ≤ L * h)
    (he : e = τ * h ^ 2) :
    (h ^ 2)⁻¹ * (-e * m + 2 * (((22 * (B * L) : ℕ) : ℝ)⁻¹) ^ 2 * 1) ≤
      -(τ * m) + 1 / (242 * (B : ℝ) ^ 2) := by
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 : (22 : ℝ) * B ≤ (22 * (B * L) : ℕ) * h := by
    push_cast
    nlinarith
  have h2 : (h ^ 2)⁻¹ * (((22 * (B * L) : ℕ) : ℝ)⁻¹) ^ 2 ≤ (484 * (B : ℝ) ^ 2)⁻¹ := by
    rw [inv_pow, ← mul_inv, ← mul_pow, mul_comm h]
    refine inv_anti₀ (by positivity) ?_
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h1 2)
    ring
  have h3 : (242 * (B : ℝ) ^ 2)⁻¹ = 2 * (484 * (B : ℝ) ^ 2)⁻¹ := by
    rw [mul_inv, mul_inv]
    ring
  have h5 : (h ^ 2)⁻¹ * h ^ 2 = 1 := inv_mul_cancel₀ (pow_pos hh 2).ne'
  rw [one_div, h3, he]
  linear_combination 2 * h2 - τ * m * h5

/-- The mass after the gauge is close to one, §5.5 [ext:4.5]. -/
private theorem shape_gauge_near {ζ β m M : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 16) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 10) (hm : 1 - 3 * β ≤ m) (hm1 : m ≤ 1) (h1 : Real.exp (-(2 * ζ)) * m ≤ M)
    (h2 : Real.exp (-(2 * ζ)) * M ≤ m) : 0 < M ∧ |1 - M| ≤ 3 * β + 4 * ζ := by
  have hq1 : 1 - 2 * ζ ≤ Real.exp (-(2 * ζ)) := by linarith [Real.add_one_le_exp (-(2 * ζ))]
  have h3 : (1 - 2 * ζ) * m ≤ M := (mul_le_mul_of_nonneg_right hq1 (by linarith)).trans h1
  have h4 : 0 < M := by nlinarith
  have h5 : (1 - 2 * ζ) * M ≤ m := (mul_le_mul_of_nonneg_right hq1 h4.le).trans h2
  refine ⟨h4, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith

/-- The deterministic step of §5.5 [ext:4.5], for a normalized vector on the plane that solves the
eigenvalue equation on one square, so that the states on tori and on the plane are treated alike:
almost all mass in one ball and no event `𝒜(D', r)` for some `r` above the critical value imply that
the vector is close to a minimizer. -/
theorem packet_near {h₀ τ₀ γ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    ∃ (r β ζ₀ : ℝ) (B₀ : ℕ), 0 < r ∧ 2 * meshRate h₀ τ₀ < r ^ 2 ∧ 0 < β ∧ β ≤ 1 / 10 ∧ 0 < ζ₀ ∧
    ∀ (B : ℕ) (ζ : ℝ), B₀ ≤ B → 0 < ζ → ζ ≤ ζ₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ lam s τ : ℝ, 0 < lam → 1 ≤ s →
      lam * Real.sqrt s ≤ 1 → |lam * Real.sqrt s - h₀| ≤ δ → |τ - τ₀| ≤ δ →
      ∀ (ω : Plane → ℝ) (ψ : Plane → ℂ), IsUnitVec ψ →
      (∀ y ∈ cbox (50 * (B * scaleLen lam s)), planeApply (invDisorder lam) ω ψ y =
        ((shiftedEdge lam + τ * (lam ^ 2 * s) : ℝ) : ℂ) * ψ y) →
      1 - 3 * β ≤ planeBlock ψ 0 (22 * (B * scaleLen lam s)) ^ 2 →
      rareDist lam s ζ (50 * (B * scaleLen lam s)) ω ≤ r * Real.sqrt s →
        NearSet h₀ τ₀ (lam * Real.sqrt s) γ ψ := by
  obtain ⟨a, δ₁, ha, hδ₁, hstab⟩ := action_stable hh₀ hh₀' hτ₀ (by linarith : 0 < γ / 3)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = meshRate h₀ τ₀ := ⟨_, rfl⟩
  have hI0 : 0 < I := by
    rw [hI]
    linarith [(meshRate_bounds hh₀ hτ₀).1]
  rw [← hI] at hstab ⊢
  -- the constants
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (2 * I + a) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = 2 * I + a := by
    rw [hr]
    exact Real.sq_sqrt (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = a / (2 * I + a) := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    positivity
  have hua : u * (2 * I + a) = a := by
    rw [hu]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (8 / (25 * τ₀ * u)))
  refine ⟨r, min (1 / 10) (γ ^ 2 / 108), min (1 / 16) (min (γ / 18) (u * τ₀ / (32 * (1 + τ₀)))), n,
    hr0, by linarith, lt_min (by norm_num) (by positivity), min_le_left _ _,
    lt_min (by norm_num) (lt_min (by linarith) (by positivity)), ?_⟩
  intro B ζ hB hζ hζ₀
  have hζ1 : ζ ≤ 1 / 16 := hζ₀.trans (min_le_left _ _)
  have hζ2 : ζ ≤ γ / 18 := hζ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hζ3 : 32 * (1 + τ₀) * ζ ≤ u * τ₀ := by
    have h1 := hζ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hBn : max 1 (8 / (25 * τ₀ * u)) ≤ (B : ℝ) := hn.trans (by exact_mod_cast hB)
  have hB1 : (1 : ℝ) ≤ B := (le_max_left _ _).trans hBn
  have hB1' : 1 ≤ B := by exact_mod_cast hB1
  have hB2 : 8 ≤ 25 * τ₀ * u * (B : ℝ) ^ 2 := by
    have h1 := (le_max_right _ _).trans hBn
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 25 * τ₀ * u by positivity)
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min (1 / 10) (γ ^ 2 / 108) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    rw [hβ]
    exact lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 / 10 := hβ.trans_le (min_le_left _ _)
  have hβ2 : β ≤ γ ^ 2 / 108 := hβ.trans_le (min_le_right _ _)
  rw [← hβ]
  refine ⟨min δ₁ (τ₀ / 2), lt_min hδ₁ (by linarith), ?_⟩
  intro lam s τ hlam hs hh1 hhn hτn ω ψ hψ heq hmass hrare
  have hτ : τ₀ / 2 ≤ τ := by
    linarith [(abs_le.1 (hτn.trans (min_le_right _ _))).1]
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 (by linarith))
  have hh2 : (lam * Real.sqrt s) ^ 2 = lam ^ 2 * s := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  obtain ⟨hL, hL1, -⟩ := shape_len hh hh1
  set L := scaleLen lam s
  set h := lam * Real.sqrt s
  have hBL : 1 ≤ B * L := Nat.mul_pos hB1' hL
  -- the cut vector
  obtain ⟨χ, h01, hχ1, hχ0, hχa, hχb⟩ := shape_cutoff (show 1 ≤ 22 * (B * L) by omega)
  have hD : ∀ x ∉ cbox (50 * (B * L)), χ x = 0 := fun x hx => by
    rw [shape_cbox] at hx
    exact hχ0 x (by omega)
  obtain ⟨hv1, hv2, hv3⟩ := shape_cut_mass hψ h01 hχ1
  have hform := shape_cut_form (h := h) (shape_memℓp.1 hψ.1) hD heq hχa hχb
  obtain ⟨v, hv⟩ : ∃ v : Plane → ℂ, v = fun x => (χ x : ℂ) * ψ x := ⟨_, rfl⟩
  rw [← hv] at hv1 hv2 hform
  have hv0 : ∀ x ∉ cbox (50 * (B * L)), v x = 0 := fun x hx => by
    rw [hv]
    simp [hD x hx]
  have hvm : 1 - 3 * β ≤ mass v := hmass.trans hv1
  have hform' : localForm lam h ω v ≤ -(τ * mass v) + 1 / (242 * (B : ℝ) ^ 2) := by
    have h4 : mass ψ = 1 := hψ.2
    rw [h4] at hform
    refine le_trans ?_ (shape_slope (m := mass v) hh hB1' hL1 (show τ * (lam ^ 2 * s) = τ * h ^ 2 by
      rw [hh2]))
    refine hform.trans_eq ?_
    ring
  -- the gauge
  obtain ⟨Y, hY, hch⟩ := charge_le hlam (by linarith : (0 : ℝ) < s) hζ hr0.le hrare
  obtain ⟨g, hg⟩ : ∃ g : Plane → ℂ, g = gaugeMul (fun x => -Y x) v := ⟨_, rfl⟩
  have hY' : ∀ x ∈ cbox (50 * (B * L)), |(fun x => -Y x) x| ≤ ζ := fun x hx => by
    rw [abs_neg]
    exact hY x hx
  have hg0 : ∀ x ∉ cbox (50 * (B * L)), g x = 0 := fun x hx => by simp [hg, gaugeMul, hv0 x hx]
  have hvg : gaugeMul Y g = v := by
    funext x
    rw [hg, gaugeMul, gaugeMul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hM1 : Real.exp (-(2 * ζ)) * mass v ≤ mass g := by
    rw [hg]
    exact shape_mass_gauge hY' hv0
  have hM2 : Real.exp (-(2 * ζ)) * mass g ≤ mass v := by
    have h1 := shape_mass_gauge hY hg0
    rwa [hvg] at h1
  have hch' := hch g hg0
  rw [hvg] at hch'
  have hact := shape_level hI0 ha hr2 hua hτ₀ hτ hζ hζ1 hζ3 hB1 hB2 (by linarith) hM1 hM2
    (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (tsum_nonneg fun _ => by positivity))
    (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (tsum_nonneg fun _ => by positivity))
    (hch'.trans hform')
  -- the mass after the gauge
  obtain ⟨hM0, hMa⟩ := shape_gauge_near hζ hζ1 hβ0 hβ1 hvm hv2 hM1 hM2
  obtain ⟨f, hf, hfA, hfg⟩ := shape_normalize (by linarith) hg0 hM0 hact
  have hnear := hstab h τ hh hh1 (hhn.trans (min_le_left _ _)) (hτn.trans (min_le_left _ _))
    f hf hfA
  -- the three distances
  have hmem : ∀ w : Plane → ℂ, (∀ x ∉ cbox (50 * (B * L)), w x = 0) → Memℓp w 2 := fun w hw =>
    shape_memℓp.2 (summable_of_ne_finset_zero (s := cbox (50 * (B * L))) fun x hx => by
      simp [hw x hx])
  have hb3 : Real.sqrt (3 * β) ≤ γ / 6 := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hb4 : 3 * β ≤ Real.sqrt (3 * β) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have n1 : NearSet h₀ τ₀ h (γ / 3 + (3 * β + 4 * ζ)) g :=
    shape_near_add hτ₀ hh hf.1 (hmem g hg0) (by linarith) (by linarith) le_rfl
      (hfg.trans (sq_le_sq' (by linarith [(abs_le.1 hMa).1]) (abs_le.1 hMa).2)) hnear
  have n2 : NearSet h₀ τ₀ h (γ / 3 + (3 * β + 4 * ζ) + 2 * ζ) v := by
    refine shape_near_add hτ₀ hh (hmem g hg0) (hmem v hv0) (by linarith) (by linarith) le_rfl ?_ n1
    have h1 := shape_gauge_dist (by linarith) hY' hv0
    rw [← hg] at h1
    exact h1.trans (mul_le_of_le_one_right (sq_nonneg _) hv2)
  refine shape_near_add (b := Real.sqrt (3 * β)) hτ₀ hh (hmem v hv0) hψ.1 (by linarith)
    (Real.sqrt_nonneg _) (by linarith) ?_ n2
  rw [Real.sq_sqrt (by linarith), hv]
  linarith

/-! ### Balls of the torus and the lift -/

section Torus

variable {l : ℕ} [NeZero l]

/-- The cyclic distance is the absolute value of the least representative of the difference. -/
private theorem shape_cyclic (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem shape_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem shape_tri (x y z : Site l) : torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [shape_cyclic]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- Membership in a ball. -/
private theorem shape_mem {x z : Site l} {r : ℕ} : z ∈ tball x r ↔ torusDist z x ≤ r := by
  simp [tball]

/-- A step of `k` sites moves a coordinate by at most `|k|`. -/
private theorem shape_step (a : ZMod l) (k : ℤ) : cyclicDist (a + (k : ZMod l)) a ≤ k.natAbs := by
  rw [shape_cyclic, add_sub_cancel_left]
  exact ZMod.natAbs_min_of_le_div_two l _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- The square of radius `R` of the plane covers the ball of radius `R` of the torus. -/
private theorem shape_ball_image (x : Site l) (R : ℕ) :
    tball x R = (cbox R).image fun p => (x.1 + (p.1 : ZMod l), x.2 + (p.2 : ZMod l)) := by
  ext z
  rw [shape_mem, Finset.mem_image]
  constructor
  · intro h
    refine ⟨((z.1 - x.1).valMinAbs, (z.2 - x.2).valMinAbs), ?_, by simp⟩
    rw [shape_cbox, planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, ← shape_cyclic,
      ← shape_cyclic]
    exact h
  · rintro ⟨p, hp, rfl⟩
    rw [shape_cbox, planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, max_le_iff] at hp
    exact max_le ((shape_step _ _).trans hp.1) ((shape_step _ _).trans hp.2)

/-- The number of sites of a square of radius `R` of the plane. -/
private theorem shape_cbox_card (R : ℕ) : (cbox R).card = (2 * R + 1) ^ 2 := by
  have h : (-(R : ℤ) + ((2 * R + 1 : ℕ) : ℤ) - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [cbox, square, Finset.card_product, Int.card_Ico, sq]
  simp only [h]

/-- The number of sites of an embedded ball. -/
private theorem shape_card (x : Site l) {R : ℕ} (hR : 2 * R + 1 ≤ l) :
    (tball x R).card = (2 * R + 1) ^ 2 := by
  have key : ∀ a b : ℤ, a.natAbs ≤ R → b.natAbs ≤ R → (a : ZMod l) = b → a = b := by
    intro a b ha hb h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b l).1 h
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  rw [shape_ball_image, Finset.card_image_of_injOn, shape_cbox_card]
  intro p hp q hq h
  have hp' := shape_cbox.1 (Finset.mem_coe.1 hp)
  have hq' := shape_cbox.1 (Finset.mem_coe.1 hq)
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at hp' hq'
  simp only [Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (key _ _ hp'.1 hq'.1 h.1) (key _ _ hp'.2 hq'.2 h.2)

/-- The number of sites of a ball. -/
private theorem shape_card_le (x : Site l) (R : ℕ) : (tball x R).card ≤ (2 * R + 1) ^ 2 := by
  rw [shape_ball_image, ← shape_cbox_card]
  exact Finset.card_image_le

omit [NeZero l] in
/-- The square of the block norm. -/
private theorem shape_vecOn (ψ : Site l → ℂ) (X : Finset (Site l)) :
    vecOn ψ X ^ 2 = ∑ y ∈ X, ‖ψ y‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The square of the norm on a ball increases with the ball. -/
private theorem shape_vecOn_mono (ψ : Site l → ℂ) {x z : Site l} {r R : ℕ}
    (h : r + torusDist z x ≤ R) : vecOn ψ (tball z r) ^ 2 ≤ vecOn ψ (tball x R) ^ 2 := by
  rw [shape_vecOn, shape_vecOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
  rw [shape_mem] at hy ⊢
  have := shape_tri y z x
  omega

/-- The average over the centres near a packet, §5.5 [ext:4.5]: a packet with an event at the radius
`50n` has weight at least `1/1058` in the sum of the averages at the radius `23n` over the centres
with the event at the radius `51n`. -/
private theorem shape_heavy {lam s ζ r : ℝ} (hlam : 0 < lam) (hs : 0 < s) (hζ : 0 ≤ ζ) {n : ℕ}
    (hn : 2 * n + 1 ≤ l) {V : Site l → ℝ} {ψ : Site l → ℂ} {z : Site l}
    (h : rareAt lam s ζ r (50 * n) z V) (hm : 1 / 2 ≤ vecOn ψ (tball z (22 * n)) ^ 2)
    [DecidablePred fun x => rareAt lam s ζ r (51 * n) x V] :
    1 ≤ 1058 * ∑ x, if rareAt lam s ζ r (51 * n) x V then ballFrac (23 * n) ψ x else 0 := by
  have hrare : ∀ x ∈ tball z n, rareAt lam s ζ r (51 * n) x V := by
    intro x hx
    rw [shape_mem, shape_symm] at hx
    have hc : planeDist ((z.1 - x.1).valMinAbs, (z.2 - x.2).valMinAbs) 0 + 50 * n ≤ 51 * n := by
      rw [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, ← shape_cyclic,
        ← shape_cyclic]
      have : max (cyclicDist z.1 x.1) (cyclicDist z.2 x.2) ≤ n := hx
      omega
    have h1 := rareDist_mono hlam hs hζ hc (torusPull x V)
    have h2 : (fun y => torusPull x V (((z.1 - x.1).valMinAbs, (z.2 - x.2).valMinAbs) + y)) =
        torusPull z V := by
      funext y
      simp only [torusPull, Prod.fst_add, Prod.snd_add, Int.cast_add, ZMod.coe_valMinAbs]
      rw [← add_assoc, ← add_assoc, add_sub_cancel, add_sub_cancel]
    rw [h2] at h1
    exact lt_of_lt_of_le h h1
  have hfrac : ∀ x ∈ tball z n, 1 / 2 / ((46 * n + 1 : ℝ) ^ 2) ≤ ballFrac (23 * n) ψ x := by
    intro x hx
    rw [shape_mem, shape_symm] at hx
    have h1 : (0 : ℝ) < (tball x (23 * n)).card :=
      Nat.cast_pos.2 (Finset.card_pos.2 ⟨x, shape_mem.2 (by simp [torusDist, cyclicDist])⟩)
    have h2 : ((tball x (23 * n)).card : ℝ) ≤ (46 * n + 1) ^ 2 := by
      refine (Nat.cast_le.2 (shape_card_le x (23 * n))).trans_eq ?_
      push_cast
      ring
    exact div_le_div₀ (sq_nonneg _) (hm.trans (shape_vecOn_mono ψ (by omega))) h1 h2
  have h0 : ∀ x, 0 ≤ if rareAt lam s ζ r (51 * n) x V then ballFrac (23 * n) ψ x else 0 := by
    intro x
    split_ifs
    · exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have h1 : ((2 * n + 1 : ℝ) ^ 2) * (1 / 2 / ((46 * n + 1 : ℝ) ^ 2)) ≤
      ∑ x, if rareAt lam s ζ r (51 * n) x V then ballFrac (23 * n) ψ x else 0 := by
    refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := tball z n) h0)
    have h2 : ((tball z n).card : ℝ) = (2 * n + 1) ^ 2 := by
      rw [shape_card z hn]
      push_cast
      ring
    rw [← h2, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
    rw [ite_eq_left (hrare x hx)]
    exact hfrac x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [← mul_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith

/-- The representatives in one period centred at `a`: the sums over the lift of (5.8) [pt:shape] are
sums over the torus. -/
private theorem shape_lift_sum (sg : ℝ) (a : Site l) (ψ : Site l → ℂ) :
    ∃ q : Site l → Plane,
      (∀ w, (a.1 + ((q w).1 : ZMod l), a.2 + ((q w).2 : ZMod l)) = w) ∧
      (∀ w, planeDist (q w) 0 = torusDist w a) ∧
      Memℓp (torusLift sg a ψ) 2 ∧
      ∀ (P : Plane → Prop) [DecidablePred P],
        ∑' y, (if P y then ‖torusLift sg a ψ y‖ ^ 2 else 0) =
          ∑ w, if P (q w) then ‖ψ w‖ ^ 2 else 0 := by
  obtain ⟨q, hq⟩ : ∃ q : Site l → Plane,
    q = fun w => ((w.1 - a.1).valMinAbs, (w.2 - a.2).valMinAbs) := ⟨_, rfl⟩
  have h1 : ∀ w, (a.1 + ((q w).1 : ZMod l), a.2 + ((q w).2 : ZMod l)) = w := fun w => by
    rw [hq]
    simp
  have hinj : Function.Injective q := fun w w' h => by rw [← h1 w, ← h1 w', h]
  have hsupp : ∀ y, torusLift sg a ψ y ≠ 0 → y ∈ Set.range q := by
    intro y hy
    unfold torusLift at hy
    split_ifs at hy with h2
    · refine ⟨(a.1 + (y.1 : ZMod l), a.2 + (y.2 : ZMod l)), ?_⟩
      rw [hq]
      simp only [add_sub_cancel_left]
      refine Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩)
        ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩) <;> omega
    · exact absurd rfl hy
  have hval : ∀ w, ‖torusLift sg a ψ (q w)‖ = ‖ψ w‖ := by
    intro w
    have h2 : (-(l : ℤ) < 2 * (q w).1 ∧ 2 * (q w).1 ≤ l) ∧ -(l : ℤ) < 2 * (q w).2 ∧
        2 * (q w).2 ≤ l := by
      have h3 := (w.1 - a.1).valMinAbs_mem_Ioc
      have h4 := (w.2 - a.2).valMinAbs_mem_Ioc
      rw [Set.mem_Ioc] at h3 h4
      rw [hq]
      dsimp only
      omega
    have h5 : ‖stagger sg (q w)‖ = 1 := by
      unfold stagger
      split_ifs <;> simp
    have h6 : a + (((q w).1 : ZMod l), ((q w).2 : ZMod l)) = w := h1 w
    rw [torusLift, ite_eq_left h2, norm_mul, h5, one_mul, h6]
  refine ⟨q, h1, fun w => ?_, ?_, fun P _ => ?_⟩
  · rw [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero, torusDist, shape_cyclic,
      shape_cyclic, hq]
  · refine shape_memℓp.2 (summable_of_hasFiniteSupport ?_)
    refine (Set.finite_range q).subset fun y hy => hsupp y fun h0 => hy ?_
    simp [h0]
  · rw [← hinj.tsum_eq, tsum_fintype]
    · exact Finset.sum_congr rfl fun w _ => by rw [hval]
    · intro y hy
      refine hsupp y fun h0 => hy ?_
      simp [h0]

/-- The lift of a unit vector is a unit vector, (5.8) [pt:shape]. -/
private theorem shape_lift_unit (sg : ℝ) (a : Site l) {ψ : Site l → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1) :
    IsUnitVec (torusLift sg a ψ) := by
  obtain ⟨q, -, -, h1, h2⟩ := shape_lift_sum sg a ψ
  refine ⟨h1, ?_⟩
  simpa [hψ] using h2 fun _ => True

/-- The norm of the lift on a square is the norm on the ball of the torus, (5.8) [pt:shape]. -/
private theorem shape_lift_block (sg : ℝ) (a : Site l) (ψ : Site l → ℂ) (R : ℕ) :
    planeBlock (torusLift sg a ψ) 0 R ^ 2 = vecOn ψ (tball a R) ^ 2 := by
  obtain ⟨q, -, h1, -, h2⟩ := shape_lift_sum sg a ψ
  rw [planeBlock, Real.sq_sqrt (tsum_nonneg fun y => by split_ifs <;> positivity),
    h2 fun y => planeDist y 0 ≤ R, shape_vecOn, tball, Finset.sum_filter]
  simp only [h1]

/-- The half-mass test (2.3) [eq:radius] passes from the lift to the torus, at the same cutoff
rounded down. -/
private theorem shape_lift_half (sg : ℝ) (a : Site l) {ψ : Site l → ℂ} {t : ℝ}
    (h : planeHalfMassWithin (torusLift sg a ψ) t) : halfMassWithin ψ (⌊t⌋₊ : ℝ) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨q, h1, -, -, h2⟩ := shape_lift_sum sg a ψ
  rw [h2 fun y => (planeDist y z : ℝ) ≤ t] at hz
  refine ⟨(a.1 + (z.1 : ZMod l), a.2 + (z.2 : ZMod l)), hz.trans (Finset.sum_le_sum fun w _ => ?_)⟩
  by_cases hw : (planeDist (q w) z : ℝ) ≤ t
  · have h3 : torusDist w (a.1 + (z.1 : ZMod l), a.2 + (z.2 : ZMod l)) ≤ planeDist (q w) z := by
      have e : ∀ (b c : ZMod l) (k m : ℤ), b + (k : ZMod l) = c →
          cyclicDist c (b + (m : ZMod l)) ≤ (k - m).natAbs := by
        intro b c k m hk
        have h4 : c = b + (m : ZMod l) + ((k - m : ℤ) : ZMod l) := by
          rw [← hk]
          push_cast
          ring
        rw [h4]
        exact shape_step _ _
      have h5 := h1 w
      exact max_le_max (e _ _ _ _ (congrArg Prod.fst h5)) (e _ _ _ _ (congrArg Prod.snd h5))
    have h6 : (torusDist w (a.1 + (z.1 : ZMod l), a.2 + (z.2 : ZMod l)) : ℝ) ≤ (⌊t⌋₊ : ℝ) := by
      exact_mod_cast h3.trans (Nat.le_floor hw)
    rw [ite_eq_left hw, ite_eq_left h6]
  · rw [ite_eq_right hw]
    split_ifs <;> positivity

/-- The alternating sign changes by the factor `sg` along a bond. -/
private theorem shape_stagger {sg : ℝ} (hsg : IsEdgeSign sg) {y w : Plane}
    (h : (y.1 - w.1).natAbs + (y.2 - w.2).natAbs = 1) :
    stagger sg w = (sg : ℂ) * stagger sg y := by
  rcases hsg with rfl | rfl
  · simp [stagger, show (1 : ℝ) ≠ -1 by norm_num]
  · have hp : Odd (w.1 + w.2) ↔ ¬Odd (y.1 + y.2) := by
      simp only [Int.odd_iff]
      omega
    simp only [stagger, true_and, hp]
    split_ifs <;> simp

/-- The hopping of (2.2) [eq:model] applied to a vector. -/
private theorem shape_hopping (f : Site l → ℂ) (p : Site l) :
    (hopping l).mulVec f p = f (p + (1, 0)) + f (p - (1, 0)) + f (p + (0, 1)) + f (p - (0, 1)) := by
  simp [Matrix.mulVec, dotProduct, hopping, add_mul, Finset.sum_add_distrib, ite_mul]

/-- The lift of a state in the potential `sg V` solves the equation for the potential `V` at the
energy `sg e` on every square inside the period, for both signs and every parity of the side. -/
private theorem shape_lift_eq {sg M e : ℝ} (hsg : IsEdgeSign sg) {V : Site l → ℝ} {ψ : Site l → ℂ}
    (hψ : TorusState M (fun y => sg * V y) e ψ) (a : Site l) {y : Plane}
    (hy : 2 * (planeDist y 0 + 1) < l) :
    planeApply M (torusPull a V) (torusLift sg a ψ) y =
      ((sg * e : ℝ) : ℂ) * torusLift sg a ψ y := by
  simp only [planeDist, Prod.fst_zero, Prod.snd_zero, sub_zero] at hy
  obtain ⟨p, hp⟩ : ∃ p : Site l, p = (a.1 + (y.1 : ZMod l), a.2 + (y.2 : ZMod l)) := ⟨_, rfl⟩
  have hφ : ∀ w : Plane, (y.1 - w.1).natAbs + (y.2 - w.2).natAbs ≤ 1 →
      torusLift sg a ψ w = stagger sg w * ψ (a.1 + (w.1 : ZMod l), a.2 + (w.2 : ZMod l)) := by
    intro w hw
    rw [torusLift, ite_eq_left (by omega), Prod.add_def]
  have hn : ∀ w : Plane, (y.1 - w.1).natAbs + (y.2 - w.2).natAbs = 1 → ∀ q : Site l,
      (a.1 + (w.1 : ZMod l), a.2 + (w.2 : ZMod l)) = q →
      torusLift sg a ψ w = (sg : ℂ) * stagger sg y * ψ q := fun w hw q hq => by
    rw [hφ w hw.le, shape_stagger hsg hw, hq]
  have h0 : torusLift sg a ψ y = stagger sg y * ψ p := by rw [hφ y (by simp), hp]
  have h1 := congrFun hψ.1 p
  rw [hamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, shape_hopping,
    Pi.smul_apply, smul_eq_mul] at h1
  have hV : torusPull a V y = V p := by rw [torusPull, hp]
  have hs2 : (sg : ℂ) * sg = 1 := by rcases hsg with rfl | rfl <;> simp
  rw [planeApply, h0, hV,
    hn (y + (1, 0)) (by simp) (p + (1, 0)) (by rw [hp]; ext <;> simp [add_assoc]),
    hn (y - (1, 0)) (by simp) (p - (1, 0)) (by rw [hp]; ext <;> simp [add_sub_assoc]),
    hn (y + (0, 1)) (by simp) (p + (0, 1)) (by rw [hp]; ext <;> simp [add_assoc]),
    hn (y - (0, 1)) (by simp) (p - (0, 1)) (by rw [hp]; ext <;> simp [add_sub_assoc])]
  push_cast at h1 ⊢
  linear_combination (sg : ℂ) * stagger sg y * h1 -
    ((V p : ℂ) / (Real.sqrt M : ℂ)) * stagger sg y * ψ p * hs2

end Torus

/-! ### Sums over the states -/

section States

variable {l : ℕ} [NeZero l]

/-- A change of sign of the potential does not change a mean. -/
private theorem shape_sign {sg : ℝ} (hsg : IsEdgeSign sg) (F : (Site l → ℝ) → ℝ≥0∞) :
    ∫⁻ V, F (fun y => sg * V y) ∂noiseLaw l = ∫⁻ V, F V ∂noiseLaw l := by
  have hsgm := noiseLaw_sign (l := l) hsg
  have hinv : Function.Involutive fun (V : Site l → ℝ) x => sg * V x := fun V => by
    funext x
    rcases hsg with rfl | rfl <;> simp
  exact hsgm.lintegral_comp_emb
    (MeasurableEquiv.ofInvolutive _ hinv hsgm.measurable).measurableEmbedding F

/-- The distance of §5.4 [ext:4.4] is a Borel function of the potential on the torus. -/
private theorem shape_dist_measurable (lam s ζ : ℝ) (R : ℕ) (x : Site l) :
    Measurable fun V : Site l → ℝ => rareDist lam s ζ R (torusPull x V) := by
  refine Continuous.measurable ?_
  exact (Metric.continuous_infDist_pt _).comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p : cbox R => continuous_apply _))

/-- The mean of a mark of the states that is at most `K` times the sum of the masses on the balls
with an event `A x`, in terms of the largest mean mass on one ball, §5.5 [ext:4.5]. -/
private theorem shape_mean_le {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {J : Set ℝ}
    (hJ : MeasurableSet J) {A : Site l → (Site l → ℝ) → Prop}
    [∀ x, DecidablePred (A x)] (hA : ∀ x, MeasurableSet {V | A x V}) {ρ : ℕ} {K q : ℝ≥0∞}
    (hK : K ≠ ∞) {m : (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞}
    (h1 : ∀ V e ψ, e ∈ J → TorusState (invDisorder lam) (fun y => sg * V y) e ψ →
      m V ψ ≤ K * ∑ x, if A x V then ENNReal.ofReal (ballFrac ρ ψ x) else 0)
    (h2 : ∀ x, ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
      if A x V then ENNReal.ofReal (ballFrac ρ ψ x) else 0) (fun y => sg * V y) ∂noiseLaw l ≤ q) :
    ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => m V ψ) (fun y => sg * V y) ∂noiseLaw l ≤
      K * ((l : ℝ≥0∞) ^ 2 * q) := by
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  have hsgm := noiseLaw_sign (l := l) hsg
  have hsq : ∀ e : ℝ, sg * (sg * e) = e := fun e => by rcases hsg with rfl | rfl <;> simp
  have hmeas : ∀ x, AEMeasurable (fun V => torusSum (invDisorder lam) J (fun _ ψ =>
      if A x V then ENNReal.ofReal (ballFrac ρ ψ x) else 0) (fun y => sg * V y)) (noiseLaw l) := by
    intro x
    have hb : Measurable fun ψ : Site l → ℂ => ENNReal.ofReal (ballFrac ρ ψ x) := by
      unfold ballFrac vecOn
      fun_prop
    have h3 := torusSum_mark_aemeasurable hM hJ
      (m := fun _ W ψ => if A x (fun y => sg * W y) then ENNReal.ofReal (ballFrac ρ ψ x) else 0)
      (Measurable.ite ((hsgm.measurable.comp measurable_snd.fst) (hA x))
        (hb.comp measurable_snd.snd) measurable_const)
      fun e W ψ c hc => by simp [ballFrac, vecOn, hc]
    refine (h3.comp_quasiMeasurePreserving hsgm.quasiMeasurePreserving).congr
      (ae_of_all _ fun V => ?_)
    simp only [Function.comp_def, hsq]
  have hpt : ∀ V : Site l → ℝ, torusSum (invDisorder lam) J (fun _ ψ => m V ψ)
      (fun y => sg * V y) ≤ K * ∑ x, torusSum (invDisorder lam) J (fun _ ψ =>
        if A x V then ENNReal.ofReal (ballFrac ρ ψ x) else 0) (fun y => sg * V y) := by
    intro V
    simp only [torusSum]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ h => ?_
    refine (h1 V e ψ h.1 h.2).trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => ?_) _)
    exact le_iSup₂ (f := fun (ψ : Site l → ℂ)
      (_ : e ∈ J ∧ TorusState (invDisorder lam) (fun y => sg * V y) e ψ) =>
        if A x V then ENNReal.ofReal (ballFrac ρ ψ x) else 0) ψ h
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ hK, lintegral_finsetSum' _ fun x _ => hmeas x]
  refine mul_le_mul_right ((Finset.sum_le_sum fun x _ => h2 x).trans_eq ?_) _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
    Nat.cast_mul, sq]

/-- The sum over the states (2.4) [eq:intensity] of a mark that is at most the sum of two marks. -/
private theorem shape_add_le {M : ℝ} {J : Set ℝ} {g g₁ g₂ : (Site l → ℂ) → ℝ≥0∞} {ω : Site l → ℝ}
    (h : ∀ e ψ, e ∈ J → TorusState M ω e ψ → g ψ ≤ g₁ ψ + g₂ ψ) :
    torusSum M J (fun _ ψ => g ψ) ω ≤
      torusSum M J (fun _ ψ => g₁ ψ) ω + torusSum M J (fun _ ψ => g₂ ψ) ω := by
  simp only [torusSum]
  rw [← tsum_add]
  refine tsum_le_tsum fun e => iSup₂_le fun ψ hψ => (h e ψ hψ.1 hψ.2).trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M ω e ψ) => g₁ ψ) ψ hψ
  · exact le_iSup₂ (f := fun (ψ : Site l → ℂ) (_ : e ∈ J ∧ TorusState M ω e ψ) => g₂ ψ) ψ hψ

end States

/-! ### The window -/

/-- The numbers of a window near a limit point, §5.3 [ext:4.3]. -/
private theorem shape_window {h₀ τ₀ δ s₀ S sg lam s : ℝ} {J : Set ℝ} {l : ℕ}
    (hw : WindowAt h₀ τ₀ δ s₀ S sg lam s J l) :
    0 < s ∧ 0 < lam * Real.sqrt s ∧ (lam * Real.sqrt s) ^ 2 = lam ^ 2 * s ∧ 0 < lam ^ 2 * s := by
  have hs : 0 < s := one_pos.trans_le hw.one_le
  have hh : 0 < lam * Real.sqrt s := mul_pos hw.lam_pos (Real.sqrt_pos.2 hs)
  exact ⟨hs, hh, by rw [mul_pow, Real.sq_sqrt hs.le], mul_pos (pow_pos hw.lam_pos 2) hs⟩

/-- A window for stronger thresholds is a window for weaker ones, §5.3 [ext:4.3]. -/
private theorem shape_window_mono {h₀ τ₀ δ δ' s₀ s₀' S S' sg lam s : ℝ} {J : Set ℝ} {l : ℕ}
    (hw : WindowAt h₀ τ₀ δ s₀ S sg lam s J l) (hδ : δ ≤ δ') (hs : s₀' ≤ s₀) (hS : S' ≤ S) :
    WindowAt h₀ τ₀ δ' s₀' S' sg lam s J l where
  sign := hw.sign
  lam_pos := hw.lam_pos
  one_le := hw.one_le
  s_ge := hs.trans hw.s_ge
  h_le := hw.h_le
  h_near := hw.h_near.trans hδ
  meas := hw.meas
  energy E hE := (hw.energy E hE).trans
    (mul_le_mul_of_nonneg_right hδ (shape_window hw).2.2.2.le)
  side := hS.trans hw.side

/-- A torus of side at least `(2a + b) / h` has side at least `a L + b`. -/
private theorem shape_side {lam s : ℝ} (hh : 0 < lam * Real.sqrt s) (hh' : lam * Real.sqrt s ≤ 1)
    {a b l : ℕ} (h : (2 * a + b : ℝ) ≤ l * (lam * Real.sqrt s)) :
    a * scaleLen lam s + b ≤ l := by
  obtain ⟨-, -, h2⟩ := shape_len hh hh'
  have h1 : (a * scaleLen lam s + b : ℝ) * (lam * Real.sqrt s) ≤ l * (lam * Real.sqrt s) := by
    refine le_trans ?_ h
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) a)
    have h4 := mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) b)
    linarith
  exact_mod_cast le_of_mul_le_mul_right h1 hh

open Classical in
/-- The packets with a rare event above the critical value, §5.5 [ext:4.5]. The average over the
centres near the packet keeps the factor `h²`, and `c` does not depend on `B`, `ζ`. -/
theorem heavy_packets_le {h₀ τ₀ r : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hr : 0 < r)
    (hr' : 2 * meshRate h₀ τ₀ < r ^ 2) : ∃ c : ℝ, 0 < c ∧ ∀ (B : ℕ) (ζ : ℝ), 1 ≤ B → 0 < ζ → ζ < 1 →
    ∃ δ s₀ S : ℝ, 0 < δ ∧ ∀ (sg lam s : ℝ) (J : Set ℝ) (l : ℕ) [NeZero l],
      WindowAt h₀ τ₀ δ s₀ S sg lam s J l →
        ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
            if ∃ z, rareAt lam s ζ r (50 * (B * scaleLen lam s)) z V ∧
              1 / 2 ≤ vecOn ψ (tball z (22 * (B * scaleLen lam s))) ^ 2 then 1 else 0)
            (fun y => sg * V y) ∂noiseLaw l ≤
          ENNReal.ofReal ((l : ℝ) ^ 2 * Real.exp (-((meshRate h₀ τ₀ + c) * s))) * volume J := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = meshRate h₀ τ₀ := ⟨_, rfl⟩
  have hI0 : 0 < I := by
    rw [hI]
    linarith [(meshRate_bounds hh₀ hτ₀).1]
  rw [← hI] at hr' ⊢
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = r ^ 2 / 2 - I := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / 2) (g / (4 * (r ^ 2 / 2 + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := (hη.trans_le (min_le_left _ _)).trans_lt (by norm_num)
  have hrate : I + 3 * g / 4 ≤ (1 - η) * r ^ 2 / 2 - η := by
    have h1 := hη.trans_le (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨g / 2, by linarith, fun B ζ hB hζ hζ' => ?_⟩
  obtain ⟨s₁, S₁, -, hmass⟩ := rare_mass_le (T := 1 + τ₀) (B := 23 * B) (B' := 51 * B) hr hη0 hη1 hζ
    hζ' (by linarith) (by omega) (by omega)
  refine ⟨1, max s₁ (4 * Real.log 1058 / g), max S₁ (4 * B + 1), one_pos, ?_⟩
  intro sg lam s J l _ hw
  obtain ⟨hs, hh, -, hw0⟩ := shape_window hw
  have hside : 2 * B * scaleLen lam s + 1 ≤ l := shape_side hh hw.h_le (by
    push_cast
    linarith [(le_max_right _ _).trans hw.side])
  have henergy : ∀ E ∈ J, |sg * E - shiftedEdge lam| ≤ (1 + τ₀) * (lam ^ 2 * s) := by
    intro E hE
    have h1 := abs_le.1 (hw.energy E hE)
    have h2 := mul_pos hτ₀ hw0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 := hmass sg lam s hw.sign hw.lam_pos ((le_max_left _ _).trans hw.s_ge) hw.h_le J hw.meas
    henergy l ((le_max_left _ _).trans hw.side)
  simp only [Nat.mul_assoc] at h2 hside
  refine (shape_mean_le (K := ENNReal.ofReal 1058)
    (A := fun x V => rareAt lam s ζ r (51 * (B * scaleLen lam s)) x V) hw.sign hw.lam_pos hw.meas
    (fun x => measurableSet_lt measurable_const
      (shape_dist_measurable lam s ζ (51 * (B * scaleLen lam s)) x)) ENNReal.ofReal_ne_top
    (fun V e ψ _ _ => ?_) h2).trans ?_
  · split_ifs with hz
    · obtain ⟨z, hz1, hz2⟩ := hz
      have h3 := ENNReal.ofReal_le_ofReal (shape_heavy hw.lam_pos hs hζ.le hside hz1 hz2)
      rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
        fun x _ => by
          split_ifs
          · exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
          · exact le_rfl] at h3
      refine h3.trans_eq (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))
      rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
    · exact bot_le
  · have e1 : (l : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((l : ℝ) ^ 2) := by
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg l), ENNReal.ofReal_natCast]
    rw [e1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h4 : (1058 : ℝ) ≤ Real.exp (g * s / 4) := by
      rw [← Real.log_le_iff_le_exp (by norm_num)]
      have h5 := (le_max_right _ _).trans hw.s_ge
      rw [div_le_iff₀ hg0] at h5
      linarith
    have h5 : Real.exp (-(((1 - η) * r ^ 2 / 2 - η) * s)) ≤ Real.exp (-((I + 3 * g / 4) * s)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hrate hs.le))
    have h6 : Real.exp (g * s / 4) * Real.exp (-((I + 3 * g / 4) * s)) =
        Real.exp (-((I + g / 2) * s)) := by
      rw [← Real.exp_add]
      ring_nf
    calc 1058 * (l : ℝ) ^ 2 * Real.exp (-(((1 - η) * r ^ 2 / 2 - η) * s))
        = (l : ℝ) ^ 2 * (1058 * Real.exp (-(((1 - η) * r ^ 2 / 2 - η) * s))) := by ring
      _ ≤ (l : ℝ) ^ 2 * (Real.exp (g * s / 4) * Real.exp (-((I + 3 * g / 4) * s))) := by gcongr
      _ = _ := by rw [h6]

/-! ### The profile -/

open Classical in
/-- The condition of (5.8) [pt:shape] on the lifts of a vector on the torus is Borel and does not
depend on the phase. -/
private theorem shape_far_mark {h₀ τ₀ h γ : ℝ} (hh₀ : 0 ≤ h₀) (hτ₀ : 0 < τ₀) (hγ : 0 < γ) (sg : ℝ)
    {l : ℕ} [NeZero l] :
    Measurable (fun ψ : Site l → ℂ =>
        if ∃ a, NearSet h₀ τ₀ h γ (torusLift sg a ψ) then (0 : ℝ≥0∞) else 1) ∧
      ∀ (ψ : Site l → ℂ) (c : ℂ), ‖c‖ = 1 →
        ((∃ a, NearSet h₀ τ₀ h γ (torusLift sg a (c • ψ))) ↔
          ∃ a, NearSet h₀ τ₀ h γ (torusLift sg a ψ)) := by
  obtain ⟨h1, h2⟩ := nearSet_measurable (h := h) hh₀ hτ₀ hγ
  constructor
  · have hL : ∀ a : Site l, Measurable (torusLift sg a : (Site l → ℂ) → Plane → ℂ) := fun a => by
      refine measurable_pi_iff.2 fun y => ?_
      unfold torusLift
      split_ifs
      · exact measurable_const.mul (measurable_pi_apply _)
      · exact measurable_const
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun a => hL a h1
  · intro ψ c hc
    have hsmul : ∀ (a : Site l) (b : ℂ) (φ : Site l → ℂ),
        torusLift sg a (b • φ) = b • torusLift sg a φ := fun a b φ => by
      funext y
      rw [Pi.smul_apply]
      unfold torusLift
      split_ifs
      · simp only [Pi.smul_apply, smul_eq_mul]
        ring
      · rw [smul_zero]
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    refine exists_congr fun a => ⟨fun h => ?_, fun h => ?_⟩
    · rw [hsmul] at h
      have h3 := h2 _ c⁻¹ (by rw [norm_inv, hc, inv_one]) h
      rwa [inv_smul_smul₀ hc0] at h3
    · rw [hsmul]
      exact h2 _ c hc h

/-- (5.8) [pt:shape]: the states whose translated lifts all have distance more than `γ` to the set
of minimizers at `(h₀, τ₀)`. -/
theorem packet_shape {h₀ τ₀ γ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    ∃ c δ s₀ S : ℝ, 0 < c ∧ 0 < δ ∧ ∀ (sg lam s : ℝ) (J : Set ℝ) (l : ℕ) (hl : 0 < l),
      WindowAt h₀ τ₀ δ s₀ S sg lam s J l →
        (Space.torus l hl).FarBound (invDisorder lam) J sg
          (NearSet h₀ τ₀ (lam * Real.sqrt s) γ) (Real.exp (-(c * s))) := by
  classical
  obtain ⟨r, β, ζ₀, B₁, hr, hr', hβ, hβ', hζ₀, hnear⟩ := packet_near hh₀ hh₀' hτ₀ hγ
  obtain ⟨c₁, hc₁, hheavy⟩ := heavy_packets_le hh₀ hh₀' hτ₀ hr hr'
  obtain ⟨c₂, hc₂, hsingle⟩ := single_packet hh₀ hh₀' hτ₀
  obtain ⟨B₂, hB₂, hsingle⟩ := hsingle β hβ hβ'
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = max B₁ B₂ := ⟨_, rfl⟩
  have hB1 : B₁ ≤ B := hB ▸ le_max_left _ _
  have hB2 : B₂ ≤ B := hB ▸ le_max_right _ _
  obtain ⟨ζ, hζd⟩ : ∃ ζ : ℝ, ζ = min ζ₀ (1 / 2) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by
    rw [hζd]
    exact lt_min hζ₀ (by norm_num)
  have hζ1 : ζ < 1 := (hζd.trans_le (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨δ₁, hδ₁, hnear⟩ := hnear B ζ hB1 hζ (hζd.trans_le (min_le_left _ _))
  obtain ⟨δ₂, s₂, S₂, hδ₂, hheavy⟩ := hheavy B ζ (by omega) hζ hζ1
  obtain ⟨δ₃, s₃, S₃, hδ₃, hsingle⟩ := hsingle B hB2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min c₁ c₂ := ⟨_, rfl⟩
  have hc0 : 0 < c₀ := by
    rw [hc₀]
    exact lt_min hc₁ hc₂
  have hc01 : c₀ ≤ c₁ := hc₀.trans_le (min_le_left _ _)
  have hc02 : c₀ ≤ c₂ := hc₀.trans_le (min_le_right _ _)
  obtain ⟨δ₄, s₄, S₄, hδ₄, hlow⟩ := packet_lower (ε := c₀ / 2) hh₀ hh₀' hτ₀ (by linarith)
  refine ⟨c₀ / 4, min (min δ₁ δ₂) (min δ₃ δ₄), max (max (4 * Real.log 2 / c₀) s₂) (max s₃ s₄),
    max (max (200 * B + 3) S₂) (max S₃ S₄), by linarith, lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    ?_⟩
  intro sg lam s J l hl hw
  have : NeZero l := ⟨hl.ne'⟩
  obtain ⟨hs, hh, hh2, hw0⟩ := shape_window hw
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hw.lam_pos 2)
  have hw2 := shape_window_mono hw ((min_le_left _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  have hw3 := shape_window_mono hw ((min_le_right _ _).trans (min_le_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))
  have hw4 := shape_window_mono hw ((min_le_right _ _).trans (min_le_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  have hδ1 := (min_le_left (min δ₁ δ₂) (min δ₃ δ₄)).trans (min_le_left _ _)
  have hside : 100 * B * scaleLen lam s + 3 ≤ l := shape_side hh hw.h_le (by
    push_cast
    linarith [((le_max_left _ _).trans (le_max_left _ _)).trans hw.side])
  rw [Nat.mul_assoc] at hside
  have h1 := hheavy sg lam s J l hw2
  have h2 := hsingle sg lam s J l hw3
  have h3 := hlow sg lam s J l hl hw4
  obtain ⟨hm1, hm2⟩ := shape_far_mark (h := lam * Real.sqrt s) (l := l) hh₀ hτ₀ hγ sg
  -- the three classes of states
  have hstate : ∀ (V : Site l → ℝ) (e : ℝ) (ψ : Site l → ℂ), e ∈ J →
      TorusState (invDisorder lam) (fun y => sg * V y) e ψ →
      (if ∃ a, NearSet h₀ τ₀ (lam * Real.sqrt s) γ (torusLift sg a ψ) then (0 : ℝ≥0∞) else 1) ≤
        (if ∃ z, 1 - 3 * β ≤ vecOn ψ (tball z (21 * (B * scaleLen lam s))) ^ 2 then 0 else 1) +
          if ∃ z, rareAt lam s ζ r (50 * (B * scaleLen lam s)) z V ∧
            1 / 2 ≤ vecOn ψ (tball z (22 * (B * scaleLen lam s))) ^ 2 then 1 else 0 := by
    intro V e ψ he hψ
    by_cases hz : ∃ z, 1 - 3 * β ≤ vecOn ψ (tball z (21 * (B * scaleLen lam s))) ^ 2
    · obtain ⟨z, hz⟩ := hz
      have hz2 : 1 - 3 * β ≤ vecOn ψ (tball z (22 * (B * scaleLen lam s))) ^ 2 :=
        hz.trans (shape_vecOn_mono ψ (by simp [torusDist, cyclicDist]; omega))
      by_cases hra : rareAt lam s ζ r (50 * (B * scaleLen lam s)) z V
      · have h4 : ∃ z, rareAt lam s ζ r (50 * (B * scaleLen lam s)) z V ∧
            1 / 2 ≤ vecOn ψ (tball z (22 * (B * scaleLen lam s))) ^ 2 := ⟨z, hra, by linarith⟩
        rw [ite_eq_left h4]
        refine le_trans ?_ le_add_self
        split_ifs
        exacts [bot_le, le_rfl]
      · suffices h4 : ∃ a, NearSet h₀ τ₀ (lam * Real.sqrt s) γ (torusLift sg a ψ) by
          rw [ite_eq_left h4]
          exact bot_le
        refine ⟨z, hnear lam s ((sg * e - shiftedEdge lam) / (lam ^ 2 * s)) hw.lam_pos hw.one_le
          hw.h_le (hw.h_near.trans hδ1) ?_ (torusPull z V) _ (shape_lift_unit sg z hψ.2) ?_ ?_
          (not_lt.1 hra)⟩
        · rw [div_sub' hw0.ne', abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
          refine ((le_of_eq ?_).trans (hw.energy e he)).trans
            (mul_le_mul_of_nonneg_right hδ1 hw0.le)
          ring_nf
        · intro y hy
          rw [shape_cbox] at hy
          rw [div_mul_cancel₀ _ hw0.ne', add_sub_cancel]
          exact shape_lift_eq hw.sign hψ z (by omega)
        · rw [shape_lift_block]
          exact hz2
    · rw [ite_eq_right hz]
      refine le_trans ?_ le_self_add
      split_ifs
      exacts [bot_le, le_rfl]
  have hsm : AEMeasurable (fun V : Site l → ℝ => torusSum (invDisorder lam) J (fun _ ψ =>
      if ∃ z, 1 - 3 * β ≤ vecOn ψ (tball z (21 * (B * scaleLen lam s))) ^ 2 then 0 else 1)
      (fun y => sg * V y)) (noiseLaw l) := by
    have hb : Measurable fun ψ : Site l → ℂ =>
        if ∃ z, 1 - 3 * β ≤ vecOn ψ (tball z (21 * (B * scaleLen lam s))) ^ 2 then (0 : ℝ≥0∞)
          else 1 := by
      refine Measurable.ite ?_ measurable_const measurable_const
      rw [Set.ofPred_exists]
      refine MeasurableSet.iUnion fun z => measurableSet_le measurable_const ?_
      unfold vecOn
      fun_prop
    exact (aemeasurable_torusSum hM hw.meas (hb.comp measurable_snd) fun e ψ u hu => by
      simp [vecOn, hu]).comp_quasiMeasurePreserving
        (noiseLaw_sign (l := l) hw.sign).quasiMeasurePreserving
  have hmean : ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
      if ∃ a, NearSet h₀ τ₀ (lam * Real.sqrt s) γ (torusLift sg a ψ) then 0 else 1) V ∂noiseLaw l ≤
      ENNReal.ofReal ((l : ℝ) ^ 2 * Real.exp (-((meshRate h₀ τ₀ + c₂) * s))) * volume J +
        ENNReal.ofReal ((l : ℝ) ^ 2 * Real.exp (-((meshRate h₀ τ₀ + c₁) * s))) * volume J := by
    rw [← shape_sign hw.sign]
    refine (lintegral_mono fun V => shape_add_le (hstate V)).trans ?_
    rw [lintegral_add_left' hsm, shape_sign hw.sign fun V =>
      torusSum (invDisorder lam) J (fun _ ψ =>
        if ∃ z, 1 - 3 * β ≤ vecOn ψ (tball z (21 * (B * scaleLen lam s))) ^ 2 then 0 else 1) V]
    exact add_le_add h2 h1
  refine ⟨aemeasurable_torusSum hM hw.meas (hm1.comp measurable_snd) fun e ψ u hu => by
    simp only [hm2 ψ u hu], ?_⟩
  have hl2 : (l : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hl.ne')
  have hl3 : (l : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top l)
  rw [ENNReal.div_le_iff hl2 hl3]
  refine hmean.trans (le_trans ?_ (mul_le_mul_left (mul_le_mul_right h3 _) _))
  have e1 : (l : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((l : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg l), ENNReal.ofReal_natCast]
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), e1, mul_comm _
    (ENNReal.ofReal ((l : ℝ) ^ 2)), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [← mul_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the rates
  have h4 : 2 ≤ Real.exp (c₀ * s / 4) := by
    rw [← Real.log_le_iff_le_exp two_pos]
    have h5 := ((le_max_left _ _).trans (le_max_left _ _)).trans hw.s_ge
    rw [div_le_iff₀ hc0] at h5
    linarith
  have h5 : ∀ c', c₀ ≤ c' → Real.exp (-((meshRate h₀ τ₀ + c') * s)) ≤
      Real.exp (-((meshRate h₀ τ₀ + c₀) * s)) := fun c' hc' =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hs.le))
  calc Real.exp (-((meshRate h₀ τ₀ + c₂) * s)) + Real.exp (-((meshRate h₀ τ₀ + c₁) * s))
      ≤ 2 * Real.exp (-((meshRate h₀ τ₀ + c₀) * s)) := by linarith [h5 c₁ hc01, h5 c₂ hc02]
    _ ≤ Real.exp (c₀ * s / 4) * Real.exp (-((meshRate h₀ τ₀ + c₀) * s)) := by gcongr
    _ = Real.exp (-(c₀ / 4 * s)) * Real.exp (-((meshRate h₀ τ₀ + c₀ / 2) * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf

/-- The upper bound of the radius at the end of §5.5 [ext:4.5], for every limit mesh. -/
theorem packet_radius {h₀ τ₀ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) :
    ∃ R c δ s₀ S : ℝ, 0 < c ∧ 0 < δ ∧ ∀ (sg lam s : ℝ) (J : Set ℝ) (l : ℕ) (hl : 0 < l),
      WindowAt h₀ τ₀ δ s₀ S sg lam s J l → 0 < volume J →
        (Space.torus l hl).IntensityTail (invDisorder lam) J
          (fun _ r => R < lam * Real.sqrt s * r) (Real.exp (-(c * s))) := by
  classical
  obtain ⟨R, δ₁, hR, hδ₁, hrad⟩ := nearSet_radius hh₀ hh₀' hτ₀
  obtain ⟨c, δ₂, s₂, S₂, hc, hδ₂, hshape⟩ :=
    packet_shape (γ := 1 / 10) hh₀ hh₀' hτ₀ (by norm_num)
  obtain ⟨δ₃, s₃, S₃, hδ₃, hlow⟩ := packet_lower (ε := 1) hh₀ hh₀' hτ₀ one_pos
  obtain ⟨δ₄, s₄, S₄, hδ₄, hup⟩ := packet_upper (ε := 1) hh₀ hh₀' hτ₀ one_pos
  refine ⟨R, c, min (min δ₁ δ₂) (min δ₃ δ₄), max s₂ (max s₃ s₄), max S₂ (max S₃ S₄), hc,
    lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄), ?_⟩
  intro sg lam s J l hl hw hJ
  have : NeZero l := ⟨hl.ne'⟩
  obtain ⟨hs, hh, -, hw0⟩ := shape_window hw
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hw.lam_pos 2)
  have hδ1 := (min_le_left (min δ₁ δ₂) (min δ₃ δ₄)).trans (min_le_left _ _)
  obtain ⟨-, h1⟩ := hshape sg lam s J l hl (shape_window_mono hw
    ((min_le_left _ _).trans (min_le_right _ _)) (le_max_left _ _) (le_max_left _ _))
  have h2 := hlow sg lam s J l hl (shape_window_mono hw
    ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _)))
  have h3 := hup sg lam s J l hl (shape_window_mono hw
    ((min_le_right _ _).trans (min_le_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hvol : volume J < ∞ := by
    have hsq : ∀ E : ℝ, sg * (sg * E) = E := fun E => by rcases hw.sign with h | h <;> simp [h]
    refine (measure_mono fun E hE => ?_).trans_lt (isCompact_Icc (a := -(|shiftedEdge lam +
      τ₀ * (lam ^ 2 * s)| + min (min δ₁ δ₂) (min δ₃ δ₄) * (lam ^ 2 * s))) (b := |shiftedEdge lam +
      τ₀ * (lam ^ 2 * s)| + min (min δ₁ δ₂) (min δ₃ δ₄) * (lam ^ 2 * s))).measure_lt_top
    have h4 : |sg * E| = |E| := by rcases hw.sign with h | h <;> simp [h]
    have h5 := abs_sub_abs_le_abs_sub (sg * E) (shiftedEdge lam + τ₀ * (lam ^ 2 * s))
    exact abs_le.1 (by linarith [hw.energy E hE])
  -- a large radius excludes a lift near the minimizers
  have hstate : ∀ (e : ℝ) (ω : Site l → ℝ) (ψ : Site l → ℂ), TorusState (invDisorder lam) ω e ψ →
      Space.ind (fun _ r => R < lam * Real.sqrt s * r) e (torusRadius ψ) ≤
        if ∃ a, NearSet h₀ τ₀ (lam * Real.sqrt s) (1 / 10) (torusLift sg a ψ) then 0 else 1 := by
    intro e ω ψ hψ
    unfold Space.ind
    split_ifs with h4 h5 h5
    · obtain ⟨a, ha⟩ := h5
      exfalso
      have h6 := shape_lift_half sg a (hrad _ hh hw.h_le (hw.h_near.trans hδ1) _
        (shape_lift_unit sg a hψ.2) ha)
      have h7 : (torusRadius ψ : ℝ) ≤ (⌊R / (lam * Real.sqrt s)⌋₊ : ℝ) :=
        Nat.cast_le.2 (Nat.sInf_le h6)
      have h8 := h7.trans (Nat.floor_le (div_pos hR hh).le)
      rw [le_div_iff₀ hh] at h8
      linarith
    · exact le_rfl
    · exact le_rfl
    · exact bot_le
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine aemeasurable_torusSum hM hw.meas ?_ fun e ψ u hu => ?_
    · exact Measurable.ite (measurable_torusRadius.comp measurable_snd
        (MeasurableSet.of_discrete (s := {n : ℕ | R < lam * Real.sqrt s * n})))
        measurable_const measurable_const
    · rw [torusRadius_smul ψ hu]
  · exact aemeasurable_torusSum hM hw.meas measurable_const fun _ _ _ _ => rfl
  · exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hJ.ne') h2
  · exact h3.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)
  · refine le_trans (ENNReal.div_le_div_right (lintegral_mono fun ω => ?_) _) h1
    exact tsum_le_tsum fun e => iSup₂_mono fun ψ hψ => hstate e ω ψ hψ.2

end AndersonEdge
