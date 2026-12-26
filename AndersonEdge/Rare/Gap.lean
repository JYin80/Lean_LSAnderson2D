module

public import AndersonEdge.Action.Zero
public import AndersonEdge.Cuts.Operator
public import AndersonEdge.Rare.Distance

/-!
# The gap off the rare event

(5.6) [pt:charge] and the gap that it gives below the critical value of `r`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-! ### The form of `K_h` -/

/-- The change of the form of `K_h`, (3.1) [gauge:units], under a change of the potential. -/
private lemma gap_form_sub {lam h : ℝ} (hlam : 0 < lam) (ω ω' : Plane → ℝ) {w : Plane → ℂ}
    {D : Finset Plane} (hw : ∀ x ∉ D, w x = 0) :
    localForm lam h ω w = localForm lam h ω' w -
      (h ^ 2)⁻¹ * (lam * ∑ x ∈ D, (ω x - ω' x) * ‖w x‖ ^ 2) := by
  have hsq : Real.sqrt (invDisorder lam) = lam⁻¹ := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hlam.le]
  have pt : ∀ x, (star (w x) * ((shiftedEdge lam : ℂ) * w x -
        planeApply (invDisorder lam) ω w x)).re =
      (star (w x) * ((shiftedEdge lam : ℂ) * w x - planeApply (invDisorder lam) ω' w x)).re -
        lam * ((ω x - ω' x) * ‖w x‖ ^ 2) := by
    intro x
    simp only [planeApply, hsq, div_inv_eq_mul, Complex.sq_norm, Complex.normSq_apply,
      Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hs : ∀ η : Plane → ℝ, ∑' x, star (w x) * ((shiftedEdge lam : ℂ) * w x -
        planeApply (invDisorder lam) η w x) =
      ∑ x ∈ D, star (w x) * ((shiftedEdge lam : ℂ) * w x -
        planeApply (invDisorder lam) η w x) :=
    fun η => tsum_eq_sum fun x hx => by simp [hw x hx]
  rw [localForm, localForm, hs, hs, Complex.re_sum, Complex.re_sum,
    Finset.sum_congr rfl fun x _ => pt x, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ### The multiplier and the local operator -/

/-- A multiplier with `|Y| ≤ ζ` on `D` keeps at least `e^{-2ζ}` of the mass, (3.2) [gauge:close]. -/
private lemma gap_mass_gauge {D : Finset Plane} {ζ : ℝ} {Y : Plane → ℝ} (hY : ∀ x ∈ D, |Y x| ≤ ζ)
    {v : Plane → ℂ} (hv : ∀ x ∉ D, v x = 0) :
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

/-- The potential of `κ(E - H)` on the square with corner `x - (R, R)` of the torus is that of the
pulled back potential on the square of radius `R`, §4 [ext:3]. -/
private lemma gap_dirPot {l : ℕ} (x : Site l) (V : Site l → ℝ) (lam κ E : ℝ) (R : ℕ) :
    dirPot lam κ E (0, 0) (2 * R + 1) (torusPull (x.1 - (R : ZMod l), x.2 - (R : ZMod l)) V) =
      dirPot lam κ E (-(R : ℤ), -(R : ℤ)) (2 * R + 1) (torusPull x V) := by
  funext p
  have h : torusPull (x.1 - (R : ZMod l), x.2 - (R : ZMod l)) V
        ((0 : ℤ) + (p.1 : ℕ), (0 : ℤ) + (p.2 : ℕ)) =
      torusPull x V (-(R : ℤ) + (p.1 : ℕ), -(R : ℤ) + (p.2 : ℕ)) := by
    simp only [torusPull]
    push_cast
    ring_nf
  simp only [dirPot, h]

/-- A lower bound of the form of `K_h + τ` on a square bounds the eigenvalues of the local Dirichlet
operator from below, §4.1 [ext:3.1]. -/
private lemma gap_dirOp {lam h τ g : ℝ} (hlam : 0 < lam) (hh : 0 < h) {a : Plane} {m : ℕ}
    {ω : Plane → ℝ} (hg : ∀ v : Plane → ℂ, (∀ y ∉ square a m, v y = 0) →
      g * mass v ≤ localForm lam h ω v + τ * mass v) (i : Fin m × Fin m) :
    g ≤ (dirOp_isHermitian (h ^ 2)⁻¹
      (dirPot lam (h ^ 2)⁻¹ (shiftedEdge lam + h ^ 2 * τ) a m ω)).eigenvalues i := by
  set hK := dirOp_isHermitian (h ^ 2)⁻¹
    (dirPot lam (h ^ 2)⁻¹ (shiftedEdge lam + h ^ 2 * τ) a m ω)
  set e : Fin m × Fin m → Plane := fun p => (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) with he
  have hinj : Function.Injective e := by
    intro p q hpq
    simp only [he, Prod.mk.injEq] at hpq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  set v : Plane → ℂ := Function.extend e (⇑(hK.eigenvectorBasis i)) 0 with hvdef
  have hvp : ∀ p : Fin m × Fin m,
      v (a.1 + (p.1 : ℕ), a.2 + (p.2 : ℕ)) = hK.eigenvectorBasis i p :=
    fun p => hinj.extend_apply _ _ p
  have hv : ∀ y ∉ square a m, v y = 0 := by
    intro y hy
    refine Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hy ?_
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    simp only [← hp, he, square, Finset.mem_product, Finset.mem_Ico]
    omega
  have hunit : ∑ p, ‖hK.eigenvectorBasis i p‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hK.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hm : mass v = 1 := by
    rw [mass, tsum_eq_sum (s := Finset.univ.image e), Finset.sum_image hinj.injOn, ← hunit]
    · exact Finset.sum_congr rfl fun p _ => by rw [hvp]
    · intro y hy
      have h0 : v y = 0 := Function.extend_apply' _ _ _ fun ⟨p, hp⟩ =>
        hy (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)
      simp [h0]
  have hform := dirOp_form_eq hlam hh (h ^ 2)⁻¹ (shiftedEdge lam + h ^ 2 * τ) a m ω v hv
  simp only [hvp] at hform
  rw [hK.mulVec_eigenvectorBasis i] at hform
  have hpt : ∀ p, (star (hK.eigenvectorBasis i p) *
      (hK.eigenvalues i • ⇑(hK.eigenvectorBasis i)) p).re =
      hK.eigenvalues i * ‖hK.eigenvectorBasis i p‖ ^ 2 := by
    intro p
    rw [Pi.smul_apply, Complex.real_smul, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hL : (∑ p, star (hK.eigenvectorBasis i p) *
      (hK.eigenvalues i • ⇑(hK.eigenvectorBasis i)) p).re = hK.eigenvalues i := by
    rw [Complex.re_sum, Finset.sum_congr rfl fun p _ => hpt p, ← Finset.mul_sum, hunit, mul_one]
  have h2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hR : (h ^ 2)⁻¹ * h ^ 2 * localForm lam h ω v +
      (h ^ 2)⁻¹ * (shiftedEdge lam + h ^ 2 * τ - shiftedEdge lam) * mass v =
      localForm lam h ω v + τ := by
    rw [hm, add_sub_cancel_left, inv_mul_cancel₀ h2, inv_mul_cancel_left₀ h2, one_mul, mul_one]
  have h1 := hg v hv
  rw [hm, mul_one, mul_one] at h1
  exact h1.trans_eq (hR.symm.trans (hform.symm.trans hL))

/-! ### The statements -/

/-- (5.6) [pt:charge] with (3.2) [gauge:close]: off the event `𝒜(D, r)` one multiplier gives the
lower form bound with the charge `r e^{2ζ} (h⁻² Σ |v|⁴)^{1/2}`, for vectors of any mass. -/
theorem charge_le {lam s ζ r : ℝ} (hlam : 0 < lam) (hs : 0 < s) (hζ : 0 < ζ) (hr : 0 ≤ r) {R : ℕ}
    {ω : Plane → ℝ} (hω : rareDist lam s ζ R ω ≤ r * Real.sqrt s) :
    ∃ Y : Plane → ℝ, (∀ x ∈ cbox R, |Y x| ≤ ζ) ∧ ∀ v : Plane → ℂ, (∀ x ∉ cbox R, v x = 0) →
      (1 - ζ) * kinetic (lam * Real.sqrt s) v - ζ * mass v -
          r * Real.exp (2 * ζ) * Real.sqrt (meshQuart (lam * Real.sqrt s) v) ≤
        localForm lam (lam * Real.sqrt s) ω (gaugeMul Y v) := by
  obtain ⟨ω', ⟨Y, hY, hf⟩, hd⟩ := rareDist_base hlam hs hζ.le R ω
  refine ⟨Y, hY, fun v hv => ?_⟩
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 hs)
  have hw : ∀ x ∉ cbox R, gaugeMul Y v x = 0 := fun x hx => by simp [gaugeMul, hv x hx]
  have hquart : ∑ x ∈ cbox R, (‖gaugeMul Y v x‖ ^ 2) ^ 2 ≤
      Real.exp (2 * ζ) ^ 2 * ∑ x ∈ cbox R, ‖v x‖ ^ 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have h1 : ‖gaugeMul Y v x‖ = Real.exp (Y x) * ‖v x‖ := by
      rw [gaugeMul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : Real.exp (Y x) ^ 4 ≤ Real.exp (2 * ζ) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith [(abs_le.1 (hY x hx)).2]
    rw [h1, ← pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hcs : ∑ x ∈ cbox R, (ω x - ω' x) * ‖gaugeMul Y v x‖ ^ 2 ≤
      rareDist lam s ζ R ω * Real.sqrt (∑ x ∈ cbox R, (‖gaugeMul Y v x‖ ^ 2) ^ 2) := by
    rw [← hd]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hS : Real.sqrt (∑ x ∈ cbox R, (‖gaugeMul Y v x‖ ^ 2) ^ 2) ≤
      Real.exp (2 * ζ) * Real.sqrt (∑ x ∈ cbox R, ‖v x‖ ^ 4) := by
    refine (Real.sqrt_le_sqrt hquart).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have herr : ∑ x ∈ cbox R, (ω x - ω' x) * ‖gaugeMul Y v x‖ ^ 2 ≤
      r * Real.sqrt s * (Real.exp (2 * ζ) * Real.sqrt (∑ x ∈ cbox R, ‖v x‖ ^ 4)) :=
    hcs.trans (mul_le_mul hω hS (Real.sqrt_nonneg _) (mul_nonneg hr (Real.sqrt_nonneg _)))
  have hq : Real.sqrt (meshQuart (lam * Real.sqrt s) v) =
      (lam * Real.sqrt s)⁻¹ * Real.sqrt (∑ x ∈ cbox R, ‖v x‖ ^ 4) := by
    rw [meshQuart, tsum_eq_sum (s := cbox R) fun x hx => by simp [hv x hx],
      Real.sqrt_mul (inv_nonneg.2 (sq_nonneg _)), Real.sqrt_inv, Real.sqrt_sq hh.le]
  have hmul : ((lam * Real.sqrt s) ^ 2)⁻¹ * (lam * (r * Real.sqrt s *
        (Real.exp (2 * ζ) * Real.sqrt (∑ x ∈ cbox R, ‖v x‖ ^ 4)))) =
      r * Real.exp (2 * ζ) * Real.sqrt (meshQuart (lam * Real.sqrt s) v) := by
    have hl := hlam.ne'
    have hs' := (Real.sqrt_pos.2 hs).ne'
    rw [hq]
    field_simp
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr hlam.le)
    (inv_nonneg.2 (sq_nonneg (lam * Real.sqrt s)))
  rw [hmul] at hle
  have hform := (abs_le.1 (hf v hv)).1
  rw [gap_form_sub hlam ω ω' hw]
  linarith

/-- The gap after (5.6) [pt:charge]: for `r < √(2 I₀)`, `I₀ = I_{h₀}(τ₀)`, off the event `𝒜(D, r)`
the operator `K_h + τ` is at least `g > 0` on `D`, uniformly near `(h₀, τ₀)`. The size of `D` does
not enter. -/
theorem packet_gap {h₀ τ₀ r : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hr : 0 ≤ r)
    (hr' : r ^ 2 < 2 * meshRate h₀ τ₀) : ∃ ζ₀ g δ : ℝ, 0 < ζ₀ ∧ ζ₀ ≤ 1 / 4 ∧ 0 < g ∧ 0 < δ ∧
    ∀ lam s ζ τ : ℝ, 0 < lam → 1 ≤ s → lam * Real.sqrt s ≤ 1 → 0 < ζ → ζ ≤ ζ₀ →
      |lam * Real.sqrt s - h₀| ≤ δ → |τ - τ₀| ≤ δ → ∀ (R : ℕ) (ω : Plane → ℝ),
      rareDist lam s ζ R ω ≤ r * Real.sqrt s → ∀ v : Plane → ℂ, (∀ x ∉ cbox R, v x = 0) →
        g * mass v ≤ localForm lam (lam * Real.sqrt s) ω v + τ * mass v := by
  -- a level between `r² / 2` and the rate at the limit point
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = (r ^ 2 / 2 + meshRate h₀ τ₀) / 2 := ⟨_, rfl⟩
  have hI0 : 0 < I := by nlinarith [sq_nonneg r]
  have hI1 : I < meshRate h₀ τ₀ := by linarith
  have hr2 : r ^ 2 < 2 * I := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = r / Real.sqrt (2 * I) := ⟨_, rfl⟩
  have hq : 0 < Real.sqrt (2 * I) := Real.sqrt_pos.2 (by linarith)
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hq]
    exact (Real.lt_sqrt hr).2 hr2
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    exact div_nonneg hr hq.le
  have hκ : 0 < 1 - θ := by linarith
  -- continuity of the rate at the limit point
  have hc : ContinuousWithinAt (fun p : ℝ × ℝ => meshRate p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.Ioi 0) (h₀, τ₀) := meshRate_continuousOn (h₀, τ₀) ⟨⟨hh₀, hh₀'⟩, hτ₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc.eventually (lt_mem_nhds hI1))
  refine ⟨min (1 / 4) ((1 - θ) * min 1 τ₀ / 16), (1 - θ) * τ₀ / 8, min (ε / 2) (τ₀ / 2),
    lt_min (by norm_num) (div_pos (mul_pos hκ (lt_min one_pos hτ₀)) (by norm_num)),
    min_le_left _ _, div_pos (mul_pos hκ hτ₀) (by norm_num),
    lt_min (by linarith) (by linarith), ?_⟩
  intro lam s ζ τ hlam hs hh1 hζ hζ0 hhn hτn R ω hω v hv
  have hh : 0 < lam * Real.sqrt s := mul_pos hlam (Real.sqrt_pos.2 (by linarith))
  have hτ2 : τ₀ / 2 ≤ τ := by
    have := (abs_le.1 (hτn.trans (min_le_right _ _))).1
    linarith
  have hτ : 0 < τ := by linarith
  have hrate : I < meshRate (lam * Real.sqrt s) τ := by
    refine hball (a := (lam * Real.sqrt s, τ)) ⟨?_, ⟨hh.le, hh1⟩, hτ⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨(hhn.trans (min_le_left _ _)).trans_lt (by linarith),
      (hτn.trans (min_le_left _ _)).trans_lt (by linarith)⟩
  obtain ⟨Y, hY, hch⟩ := charge_le hlam (by linarith : (0 : ℝ) < s) hζ hr hω
  -- the test `f = e^{-Y} v`
  obtain ⟨f, hf⟩ : ∃ f : Plane → ℂ, f = gaugeMul (fun x => -Y x) v := ⟨_, rfl⟩
  have hf0 : ∀ x ∉ cbox R, f x = 0 := fun x hx => by simp [hf, gaugeMul, hv x hx]
  have hvf : gaugeMul Y f = v := by
    funext x
    rw [hf, gaugeMul, gaugeMul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hm1 : Real.exp (-(2 * ζ)) * mass f ≤ mass v := by
    have := gap_mass_gauge hY hf0
    rwa [hvf] at this
  have hm2 : Real.exp (-(2 * ζ)) * mass v ≤ mass f := by
    rw [hf]
    exact gap_mass_gauge (Y := fun x => -Y x) (fun x hx => by rw [abs_neg]; exact hY x hx) hv
  have hmem : Memℓp f 2 :=
    memℓp_gen (summable_of_ne_finset_zero (s := cbox R) fun x hx => by simp [hf0 x hx])
  have hQ0 : 0 ≤ meshQuart (lam * Real.sqrt s) f :=
    mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (tsum_nonneg fun _ => by positivity)
  have hd0 : 0 ≤ kinetic (lam * Real.sqrt s) f :=
    mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (tsum_nonneg fun _ => by positivity)
  have hmf : 0 ≤ mass f := tsum_nonneg fun _ => by positivity
  have hmv : 0 ≤ mass v := tsum_nonneg fun _ => by positivity
  have hroot : Real.sqrt (meshQuart (lam * Real.sqrt s) f) ≤
      (τ * mass f + kinetic (lam * Real.sqrt s) f) / Real.sqrt (2 * I) := by
    have hX : 0 ≤ τ * mass f + kinetic (lam * Real.sqrt s) f :=
      add_nonneg (mul_nonneg hτ.le hmf) hd0
    rw [le_div_iff₀ hq, ← Real.sqrt_mul hQ0]
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hX)
    calc meshQuart (lam * Real.sqrt s) f * (2 * I)
        ≤ meshQuart (lam * Real.sqrt s) f * (2 * meshRate (lam * Real.sqrt s) τ) :=
          mul_le_mul_of_nonneg_left (by linarith) hQ0
      _ = 2 * meshRate (lam * Real.sqrt s) τ * meshQuart (lam * Real.sqrt s) f := by ring
      _ ≤ _ := (meshRate_le hh hτ hmem).2
  have hcharge : r * Real.exp (2 * ζ) * Real.sqrt (meshQuart (lam * Real.sqrt s) f) ≤
      θ * Real.exp (2 * ζ) * (τ * mass f + kinetic (lam * Real.sqrt s) f) := by
    refine (mul_le_mul_of_nonneg_left hroot (mul_nonneg hr (Real.exp_pos _).le)).trans_eq ?_
    rw [hθ]
    ring
  -- the two coefficients
  have hζ1 : ζ ≤ 1 / 4 := hζ0.trans (min_le_left _ _)
  have hζκ : ζ ≤ (1 - θ) * min 1 τ₀ / 16 := hζ0.trans (min_le_right _ _)
  have hk1 : ζ ≤ (1 - θ) / 16 := by
    have := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) τ₀) hκ.le
    linarith
  have hk2 : ζ ≤ (1 - θ) * τ₀ / 16 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) τ₀) hκ.le
    linarith
  have e1 : Real.exp (2 * ζ) ≤ 1 + 4 * ζ := by
    have h0 : |2 * ζ| = 2 * ζ := abs_of_pos (by linarith)
    have := Real.abs_exp_sub_one_le (x := 2 * ζ) (by rw [h0]; linarith)
    rw [h0] at this
    linarith [(abs_le.1 this).2]
  have e2 : 1 - 2 * ζ ≤ Real.exp (-(2 * ζ)) := by linarith [Real.add_one_le_exp (-(2 * ζ))]
  have hθe : θ * Real.exp (2 * ζ) ≤ θ + 4 * ζ := by
    have h1 := mul_le_mul_of_nonneg_left e1 hθ0
    have h2 := mul_le_mul_of_nonneg_right hθ1.le (show 0 ≤ 4 * ζ by linarith)
    linarith
  have c1 : 0 ≤ 1 - ζ - θ * Real.exp (2 * ζ) := by linarith
  have c2 : (1 - θ) * τ₀ / 4 ≤ (Real.exp (-(2 * ζ)) - θ * Real.exp (2 * ζ)) * τ - ζ := by
    have c3 : 5 * (1 - θ) / 8 ≤ Real.exp (-(2 * ζ)) - θ * Real.exp (2 * ζ) := by linarith
    have c4 := mul_le_mul c3 hτ2 (by linarith) (le_trans (by linarith) c3)
    linarith
  -- the sum of the two bounds
  have hQ := hch f hf0
  rw [hvf] at hQ
  have h5 := mul_le_mul_of_nonneg_left hm1 hτ.le
  have h6 := mul_le_mul_of_nonneg_right c2 hmf
  have h7 : mass v / 2 ≤ mass f := by
    have h1 := mul_le_mul_of_nonneg_right
      (show 1 / 2 ≤ Real.exp (-(2 * ζ)) by linarith) hmv
    linarith
  have h8 := mul_nonneg c1 hd0
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ (1 - θ) * τ₀ / 4 by
    exact div_nonneg (mul_nonneg hκ.le hτ₀.le) (by norm_num))
  linarith

/-- The same gap for the operator on a torus, both signs, §5.4 [ext:4.4]. -/
theorem hasGap_of_local {sg lam h τ g : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (hh : 0 < h)
    {l : ℕ} [NeZero l] {x : Site l} {R : ℕ} (hR : 2 * R + 2 ≤ l) {V : Site l → ℝ}
    (hg : ∀ v : Plane → ℂ, (∀ y ∉ cbox R, v y = 0) →
      g * mass v ≤ localForm lam h (torusPull x V) v + τ * mass v) :
    HasGap sg lam (h ^ 2)⁻¹ (shiftedEdge lam + h ^ 2 * τ) g (tball x R) V := by
  refine ((boxWeight_ball hsg lam (h ^ 2)⁻¹ (shiftedEdge lam + h ^ 2 * τ) V x hR).2 g).2
    fun i => ?_
  rw [gap_dirPot]
  exact gap_dirOp hlam hh hg i

end AndersonEdge
