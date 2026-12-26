module

public import AndersonEdge.Action.Profile
public import AndersonEdge.Plane.Total

/-!
# The lift of a state on a torus

The distance to the set of minimizers under translations and small changes, and the comparison of
the lifts of a torus function at two centres. The lift at some centre may be cut by its window, so
the tolerance changes from `γ² / 48` to `γ`; this serves the profile clause on the plane,
§6.1 [ext:5.1] and §6.2 [ext:5.2].
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

section

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ### Norms in `L²(ℝ²)` and step functions -/

/-- Lebesgue measure on the plane is a Haar measure. -/
private lemma lift_haar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] lift_haar

/-- Square summability on the lattice. -/
private lemma lift_memℓp {f : Plane → ℂ} : Memℓp f 2 ↔ Summable fun x => ‖f x‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp

/-- The square of the `L²` norm as a lower integral. -/
private lemma lift_norm_sq {F : ℝ × ℝ → ℂ} (hF : AEStronglyMeasurable F volume) :
    eLpNorm F 2 volume ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- The bound in the condition of (5.8) [pt:shape] as a bound on the `L²` norm. -/
private lemma lift_dist_iff {F : ℝ × ℝ → ℂ} (hF : AEStronglyMeasurable F volume) (ε : ℝ) :
    ∫⁻ x, ‖F x‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2) ↔ eLpNorm F 2 volume ≤ ENNReal.ofReal |ε| := by
  rw [← lift_norm_sq hF, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
    ENNReal.pow_le_pow_left_iff two_ne_zero]

/-- The `L²` norm in terms of the mass. -/
private lemma lift_norm_eq {F : ℝ × ℝ → ℂ} (hF : MemLp F 2 volume) :
    eLpNorm F 2 volume = ENNReal.ofReal √(cMass F) := by
  have h0 : 0 ≤ cMass F := integral_nonneg fun _ => by positivity
  have h1 : eLpNorm F 2 volume ^ 2 = ENNReal.ofReal √(cMass F) ^ 2 := by
    rw [lift_norm_sq hF.aestronglyMeasurable, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt h0, cMass, ofReal_integral_eq_lintegral_ofReal
        (hF.integrable_norm_pow two_ne_zero) (Eventually.of_forall fun _ => by positivity)]
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact le_antisymm ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1.le)
    ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1.ge)

/-- The `L²` norm of a step function is the `ℓ²` norm of the lattice function. -/
private lemma lift_step {h : ℝ} (hh : 0 < h) {f : Plane → ℂ} (hf : Memℓp f 2) :
    eLpNorm (stepFun h f) 2 volume = ENNReal.ofReal √(mass f) := by
  obtain ⟨h1, -, h2, -⟩ := step_integrals hh hf
  rw [lift_norm_eq h1, h2]

/-- The cell index on a line is measurable. -/
private lemma lift_measurable_floor (h : ℝ) : Measurable fun t : ℝ => ⌊t / h⌋ := by
  refine measurable_to_countable' fun k => ?_
  have e : (fun t : ℝ => ⌊t / h⌋) ⁻¹' {k} = (fun t => t / h) ⁻¹' Set.Ico (k : ℝ) (k + 1) := by
    ext t
    simp [Int.floor_eq_iff]
  rw [e]
  exact measurableSet_Ico.preimage (measurable_id.div_const h)

/-- The squared `L²` norm of a step function is the squared `ℓ²` norm of the lattice function. -/
private lemma lift_lintegral_stepFun {h : ℝ} (hh : h ≠ 0) (g : Plane → ℂ) :
    ∫⁻ x, ‖stepFun h g x‖ₑ ^ 2 = ∑' n, ‖g n‖ₑ ^ 2 := by
  have mf : Measurable fun t : ℝ => ⌊t / h⌋ := lift_measurable_floor h
  have mc : Measurable fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane) :=
    (mf.comp measurable_fst).prodMk (mf.comp measurable_snd)
  have v1 : ∀ k : ℤ, volume ((fun t : ℝ => ⌊t / h⌋) ⁻¹' {k}) = ENNReal.ofReal |h| := fun k => by
    have e : (fun t : ℝ => ⌊t / h⌋) ⁻¹' {k} =
        (fun t => t * h⁻¹) ⁻¹' Set.Ico (k : ℝ) (k + 1) := by
      ext t
      simp [Int.floor_eq_iff, div_eq_mul_inv]
    rw [e, Real.volume_preimage_mul_right (inv_ne_zero hh), inv_inv, Real.volume_Ico]
    simp
  have v2 : ∀ n : Plane,
      volume ((fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane)) ⁻¹' {n}) =
        ENNReal.ofReal |h| * ENNReal.ofReal |h| := fun n => by
    have e : (fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane)) ⁻¹' {n} =
        ((fun t : ℝ => ⌊t / h⌋) ⁻¹' {n.1}) ×ˢ ((fun t : ℝ => ⌊t / h⌋) ⁻¹' {n.2}) := by
      ext x
      simp [Prod.ext_iff]
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, v1, v1]
  have e : ∀ n : Plane, ‖g n / (h : ℂ)‖ₑ ^ 2 * (ENNReal.ofReal |h| * ENNReal.ofReal |h|) =
      ‖g n‖ₑ ^ 2 := fun n => by
    have h1 : ‖(h : ℂ)‖ₑ = ENNReal.ofReal |h| := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖g n‖ₑ = ‖g n / (h : ℂ)‖ₑ * ‖(h : ℂ)‖ₑ := by
      rw [← eNorm_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hh)]
    rw [h2, h1]
    ring
  calc ∫⁻ x, ‖stepFun h g x‖ₑ ^ 2
      = ∫⁻ n, ‖g n / (h : ℂ)‖ₑ ^ 2
          ∂(volume.map fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane)) :=
        (lintegral_map (f := fun n : Plane => ‖g n / (h : ℂ)‖ₑ ^ 2)
          (measurable_of_countable _) mc).symm
    _ = ∑' n, ‖g n‖ₑ ^ 2 := by
        rw [lintegral_countable']
        exact tsum_congr fun n => by rw [Measure.map_apply mc (.singleton n), v2, e]

/-- A step function is measurable. -/
private lemma lift_step_aesm (h : ℝ) (g : Plane → ℂ) :
    AEStronglyMeasurable (stepFun h g) volume :=
  ((measurable_of_countable fun n : Plane => g n / (h : ℂ)).comp
    (((lift_measurable_floor h).comp measurable_fst).prodMk
      ((lift_measurable_floor h).comp measurable_snd))).aestronglyMeasurable

/-- Dilation by `√τ` with the factor `√τ` preserves the mass on the plane. -/
private lemma lift_dilate {τ : ℝ} (hτ : 0 < τ) (F : ℝ × ℝ → ℂ) :
    cMass (fun x => √τ • F (√τ • x)) = cMass F := by
  have h1 : ∀ x : ℝ × ℝ, ‖√τ • F (√τ • x)‖ ^ 2 = τ * (fun y => ‖F y‖ ^ 2) (√τ • x) := fun x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hτ.le]
  simp only [cMass, h1]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun y => ‖F y‖ ^ 2)]
  simp [Real.sq_sqrt hτ.le, abs_of_pos hτ, hτ.ne']

/-- The dilation keeps square integrability. -/
private lemma lift_dilate_memLp {τ : ℝ} (hτ : 0 < τ) {w w₁ w₂ : ℝ × ℝ → ℂ} (hw : MemH w w₁ w₂) :
    MemLp (fun x => √τ • w (√τ • x)) 2 volume :=
  (memH_dilate hw (Real.sqrt_pos.2 hτ)).1.const_smul (√τ)

/-- Translations preserve Lebesgue measure on the plane. -/
private lemma lift_mp (a : ℝ × ℝ) :
    MeasurePreserving (fun x : ℝ × ℝ => x + a) volume volume :=
  measurePreserving_add_right volume a

/-- Step functions are linear in the lattice function. -/
private lemma lift_step_sub (h : ℝ) (g f : Plane → ℂ) (x : ℝ × ℝ) :
    stepFun h (fun y => g y - f y) x = stepFun h g x - stepFun h f x := by
  simp [stepFun, sub_div]

/-- The point of the plane at a site, on the mesh `h`, as a translation of the step function. -/
private lemma lift_step_shift {h : ℝ} (hh : h ≠ 0) (g : Plane → ℂ) (a : Plane) (x : ℝ × ℝ) :
    stepFun h (fun y => g (y + a)) x = stepFun h g (x + (h * a.1, h * a.2)) := by
  simp [stepFun, add_div, mul_div_cancel_left₀ _ hh, Int.floor_add_intCast, Prod.add_def]

/-! ### Tightness from compactness modulo translations -/

/-- An element of `L²` has small mass outside a large ball. -/
private lemma lift_tail {Q : ℝ × ℝ → ℂ} (hQ : MemLp Q 2 volume) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℕ, eLpNorm Q 2 (volume.restrict (Metric.closedBall 0 (ρ : ℝ))ᶜ) ≤ ENNReal.ofReal η := by
  obtain ⟨f, hc, hn, -, -⟩ := MemLp.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top hQ (ε := ENNReal.ofReal η) (by simpa using hη)
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨⌈r⌉₊, le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    ((eLpNorm_mono_measure (Q - f) Measure.restrict_le_self).trans hn)⟩
  refine (ae_restrict_iff' measurableSet_closedBall.compl).2 (Eventually.of_forall fun x hx => ?_)
  have h1 : f x = 0 := by
    by_contra h
    exact hx (Metric.closedBall_subset_closedBall (Nat.le_ceil r) (hr (subset_tsupport _ h)))
  rw [Pi.sub_apply, h1, sub_zero]

/-- A set of `L²` functions that is compact modulo translations is uniformly tight modulo
translations, as at the end of §5.5 [ext:4.5]. -/
private lemma lift_tight {M : Set (ℝ × ℝ → ℂ)} (hM : ∀ P ∈ M, MemLp P 2 volume)
    (hc : ∀ P : ℕ → ℝ × ℝ → ℂ, (∀ n, P n ∈ M) → ∃ (k : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (Q : ℝ × ℝ → ℂ),
      StrictMono k ∧ MemLp Q 2 volume ∧
        Tendsto (fun n => cMass fun x => P (k n) (x + z n) - Q x) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∃ ρ : ℕ, ∀ P ∈ M, ∃ c : ℝ × ℝ,
      eLpNorm P 2 (volume.restrict (Metric.closedBall c (ρ : ℝ))ᶜ) ≤ ENNReal.ofReal η := by
  by_contra H
  push Not at H
  choose P hP hlt using H
  obtain ⟨k, z, Q, hk, hQ, hl⟩ := hc P hP
  obtain ⟨ρ, hρ⟩ := lift_tail hQ (half_pos hη)
  obtain ⟨n, h1, h2⟩ := ((hl.eventually (gt_mem_nhds (pow_pos (half_pos hη) 2))).and
    (hk.tendsto_atTop.eventually_ge_atTop ρ)).exists
  have m1 : MemLp (fun x => P (k n) (x + z n)) 2 volume :=
    (hM _ (hP (k n))).comp_measurePreserving (lift_mp (z n))
  have h3 : eLpNorm (fun x => P (k n) (x + z n) - Q x) 2 volume ≤ ENNReal.ofReal (η / 2) := by
    refine (lift_norm_eq (m1.sub hQ)).trans_le ?_
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨(half_pos hη).le, h1.le⟩)
  set B : Set (ℝ × ℝ) := (Metric.closedBall 0 (ρ : ℝ))ᶜ with hB
  have h4 : eLpNorm (fun x => P (k n) (x + z n)) 2 (volume.restrict B) ≤ ENNReal.ofReal η := by
    have e : (fun x => P (k n) (x + z n)) = (fun x => P (k n) (x + z n) - Q x) + Q := by
      funext x
      simp
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans ?_
    rw [← add_halves η, ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]
    exact add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h3) hρ
  refine (hlt (k n) (z n)).not_ge (le_trans ?_ h4)
  have h5 : (fun x : ℝ × ℝ => x + z n) ⁻¹' (Metric.closedBall (z n) (ρ : ℝ))ᶜ = B := by
    ext y
    simp [hB, dist_eq_norm]
  have h6 := (lift_mp (z n)).restrict_preimage
    (measurableSet_closedBall (x := z n) (ε := (ρ : ℝ))).compl
  rw [h5] at h6
  rw [show (fun x => P (k n) (x + z n)) = P (k n) ∘ fun x => x + z n from funext fun _ => rfl,
    eLpNorm_comp_measurePreserving (hM _ (hP (k n))).aestronglyMeasurable.restrict h6]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (Set.compl_subset_compl.2
    (Metric.closedBall_subset_closedBall (Nat.cast_le.2 h2))) le_rfl)

/-! ### The set of minimizers in `L²(ℝ²)` -/

/-- A translate of an optimizer is an optimizer. -/
private lemma lift_opt_shift {w w₁ w₂ : ℝ × ℝ → ℂ} (hw : IsOptimizer w w₁ w₂) (z : ℝ × ℝ) :
    IsOptimizer (fun x => w (x + z)) (fun x => w₁ (x + z)) (fun x => w₂ (x + z)) :=
  ⟨memH_translate hw.1 z,
    (integral_add_right_eq_self (fun x => ‖w x‖ ^ 2) z).trans hw.2.1,
    (integral_add_right_eq_self (fun x => ‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) z).trans hw.2.2.1,
    (integral_add_right_eq_self (fun x => ‖w x‖ ^ 4) z).trans hw.2.2.2⟩

/-- A translate of a square summable function has the same mass. -/
private lemma lift_shift_mass {f : Plane → ℂ} (hf : Memℓp f 2) (z : Plane) :
    Memℓp (fun x => f (x + z)) 2 ∧ mass (fun x => f (x + z)) = mass f :=
  ⟨lift_memℓp.2 ((Equiv.addRight z).summable_iff.2 (lift_memℓp.1 hf)),
    (Equiv.addRight z).tsum_eq fun x => ‖f x‖ ^ 2⟩

/-- A translate of a lattice minimizer is a minimizer. -/
private lemma lift_min_shift {h τ : ℝ} {f : Plane → ℂ} (hf : IsUnitVec f)
    (hm : meshAction h τ f = meshRate h τ) (z : Plane) :
    IsUnitVec (fun x => f (x + z)) ∧ meshAction h τ (fun x => f (x + z)) = meshRate h τ := by
  have t : ∀ F : Plane → ℝ, ∑' x, F (x + z) = ∑' x, F x := fun F => (Equiv.addRight z).tsum_eq F
  refine ⟨⟨(lift_shift_mass hf.1 z).1, (t fun x => ‖f x‖ ^ 2).trans hf.2⟩, ?_⟩
  have k : kinetic h (fun x => f (x + z)) = kinetic h f := by
    rw [kinetic, kinetic, ← t fun x => ‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2]
    simp only [add_right_comm]
  have q : meshQuart h (fun x => f (x + z)) = meshQuart h f := by
    rw [meshQuart, meshQuart, t fun x => ‖f x‖ ^ 4]
  rw [← hm, meshAction, meshAction, k, q]

/-- The dilated optimizers, or the step functions on the unit mesh of the lattice minimizers: unit
functions, invariant under translations by the mesh, and compact modulo translations. `NearSet` is
the distance to them. -/
private lemma lift_data (h₀ : ℝ) {τ₀ h : ℝ} (hτ₀ : 0 < τ₀) (hh : 0 < h) :
    ∃ (r : ℝ) (M : Set (ℝ × ℝ → ℂ)), 0 < r ∧ (∀ P ∈ M, MemLp P 2 volume ∧ cMass P = 1) ∧
      (∀ P ∈ M, ∀ a : Plane, (fun x => P (x + (r * a.1, r * a.2))) ∈ M) ∧
      (∀ (ε : ℝ) (g : Plane → ℂ), NearSet h₀ τ₀ h ε g ↔ ∃ P ∈ M,
        eLpNorm (fun x => stepFun r g x - P x) 2 volume ≤ ENNReal.ofReal |ε|) ∧
      (0 ≤ h₀ → ∀ P : ℕ → ℝ × ℝ → ℂ, (∀ n, P n ∈ M) →
        ∃ (k : ℕ → ℕ) (z : ℕ → ℝ × ℝ) (Q : ℝ × ℝ → ℂ), StrictMono k ∧ MemLp Q 2 volume ∧
          Tendsto (fun n => cMass fun x => P (k n) (x + z n) - Q x) atTop (𝓝 0)) := by
  rcases eq_or_ne h₀ 0 with rfl | h0
  · refine ⟨h, {P | ∃ w w₁ w₂ : ℝ × ℝ → ℂ, IsOptimizer w w₁ w₂ ∧
      P = fun x => √τ₀ • w (√τ₀ • x)}, hh, ?_, ?_, fun ε g => ?_, fun _ P hP => ?_⟩
    · rintro P ⟨w, w₁, w₂, hw, rfl⟩
      exact ⟨lift_dilate_memLp hτ₀ hw.1, (lift_dilate hτ₀ w).trans hw.2.1⟩
    · rintro P ⟨w, w₁, w₂, hw, rfl⟩ a
      refine ⟨_, _, _, lift_opt_shift hw (√τ₀ • (h * a.1, h * a.2)), ?_⟩
      funext x
      simp only [smul_add]
    · rw [NearSet, ite_eq_left rfl]
      constructor
      · rintro ⟨w, w₁, w₂, hw, hd⟩
        exact ⟨_, ⟨w, w₁, w₂, hw, rfl⟩, (lift_dist_iff ((lift_step_aesm h g).sub
          (lift_dilate_memLp hτ₀ hw.1).aestronglyMeasurable) ε).1 hd⟩
      · rintro ⟨P, ⟨w, w₁, w₂, hw, rfl⟩, hd⟩
        exact ⟨w, w₁, w₂, hw, (lift_dist_iff ((lift_step_aesm h g).sub
          (lift_dilate_memLp hτ₀ hw.1).aestronglyMeasurable) ε).2 hd⟩
    · choose w w₁ w₂ hw hPw using hP
      have hm : Tendsto (fun n => cMass (w n)) atTop (𝓝 1) := by
        simp only [fun n => (hw n).2.1]
        exact tendsto_const_nhds
      have hA : Tendsto (fun n => cAction 1 (w n) (w₁ n) (w₂ n)) atTop (𝓝 (2 * 1 / gnConst)) := by
        have e : ∀ n, cAction 1 (w n) (w₁ n) (w₂ n) = 2 * 1 / gnConst := fun n => by
          rw [cAction, (hw n).2.2.1, (hw n).2.2.2]
          ring
        simp only [e]
        exact tendsto_const_nhds
      obtain ⟨k, z, g, g₁, g₂, hk, hg, hl, -⟩ :=
        lemma14_zero (τ := fun _ => 1) one_pos tendsto_const_nhds (fun n => (hw n).1) hm hA
      simp only [Real.sqrt_one, one_smul] at hl
      refine ⟨k, fun n => (√τ₀)⁻¹ • z n, _, hk, lift_dilate_memLp hτ₀ hg.1, hl.congr fun n => ?_⟩
      rw [← lift_dilate hτ₀ fun x => w (k n) (x + z n) - g x]
      simp only [hPw, smul_add, smul_inv_smul₀ (Real.sqrt_pos.2 hτ₀).ne', smul_sub]
  · have hG : ∀ u : Plane → ℂ, IsUnitVec u → MemLp (stepFun 1 u) 2 volume := fun u hu =>
      (step_integrals one_pos hu.1).1
    refine ⟨1, {P | ∃ f, IsUnitVec f ∧ meshAction h₀ τ₀ f = meshRate h₀ τ₀ ∧ P = stepFun 1 f},
      one_pos, ?_, ?_, fun ε g => ?_, fun hh₀ P hP => ?_⟩
    · rintro P ⟨f, hf, -, rfl⟩
      exact ⟨hG f hf, (step_integrals one_pos hf.1).2.2.1.trans hf.2⟩
    · rintro P ⟨f, hf, hm, rfl⟩ a
      obtain ⟨h1, h2⟩ := lift_min_shift hf hm a
      exact ⟨_, h1, h2, funext fun x => (lift_step_shift one_ne_zero f a x).symm⟩
    · have e : ∀ f, IsUnitVec f → (∑' x, ‖g x - f x‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2) ↔
          eLpNorm (fun x => stepFun 1 g x - stepFun 1 f x) 2 volume ≤ ENNReal.ofReal |ε|) :=
        fun f hf => by
          refine Iff.trans ?_ (lift_dist_iff ((lift_step_aesm 1 g).sub (lift_step_aesm 1 f)) ε)
          rw [← lift_lintegral_stepFun one_ne_zero fun x => g x - f x]
          simp only [lift_step_sub, Pi.sub_apply]
      rw [NearSet, ite_eq_right h0]
      constructor
      · rintro ⟨f, hf, hm, hd⟩
        exact ⟨_, ⟨f, hf, hm, rfl⟩, (e f hf).1 hd⟩
      · rintro ⟨P, ⟨f, hf, hm, rfl⟩, hd⟩
        exact ⟨f, hf, hm, (e f hf).2 hd⟩
    · choose f hf hfm hPf using hP
      have hA : Tendsto (fun n => meshAction h₀ τ₀ (f n)) atTop (𝓝 (meshRate h₀ τ₀)) := by
        simp only [hfm]
        exact tendsto_const_nhds
      have hpos := lt_of_le_of_ne hh₀ h0.symm
      obtain ⟨k, z, g, hk, hg, -, hl⟩ := lemma14_pos (h := fun _ => h₀) (τ := fun _ => τ₀) hpos
        hτ₀ (fun _ => hpos) tendsto_const_nhds tendsto_const_nhds hf hA
      refine ⟨k, fun n => (1 * (z n).1, 1 * (z n).2), _, hk, hG g hg, hl.congr fun n => ?_⟩
      refine (step_integrals one_pos
        ((lift_shift_mass (hf (k n)).1 (z n)).1.sub hg.1)).2.2.1.symm.trans ?_
      refine congrArg cMass (funext fun x => ?_)
      rw [hPf, ← lift_step_shift one_ne_zero, ← lift_step_sub]
      exact congrArg (fun u => stepFun 1 u x) (funext fun y => Pi.sub_apply _ _ y)

/-! ### The lift as a sum over the torus -/

/-- The representatives in one period centred at `a`: the sums over the lift are sums over the
torus. -/
private lemma lift_sum {l : ℕ} [NeZero l] (sg : ℝ) (a : Site l) (ψ : Site l → ℂ)
    {q : Site l → Plane} (hq : q = fun w => ((w.1 - a.1).valMinAbs, (w.2 - a.2).valMinAbs)) :
    (∀ w, a + (((q w).1 : ZMod l), ((q w).2 : ZMod l)) = w) ∧
      (∀ y, torusLift sg a ψ y ≠ 0 → q (a + ((y.1 : ZMod l), (y.2 : ZMod l))) = y) ∧
      (∀ w, torusLift sg a ψ (q w) = stagger sg (q w) * ψ w) ∧
      Memℓp (torusLift sg a ψ) 2 ∧
      ∀ (P : Plane → Prop) [DecidablePred P],
        ∑' y, (if P y then ‖torusLift sg a ψ y‖ ^ 2 else 0) =
          ∑ w, if P (q w) then ‖ψ w‖ ^ 2 else 0 := by
  have h1 : ∀ w, a + (((q w).1 : ZMod l), ((q w).2 : ZMod l)) = w := fun w => by
    rw [hq]
    simp [Prod.ext_iff]
  have hinj : Function.Injective q := fun w w' h => by rw [← h1 w, ← h1 w', h]
  have hsupp : ∀ y, torusLift sg a ψ y ≠ 0 → q (a + ((y.1 : ZMod l), (y.2 : ZMod l))) = y := by
    intro y hy
    unfold torusLift at hy
    split_ifs at hy with h2
    · rw [hq]
      simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
      refine Prod.ext ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩)
        ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩) <;> omega
    · exact absurd rfl hy
  have hval : ∀ w, torusLift sg a ψ (q w) = stagger sg (q w) * ψ w := by
    intro w
    have h2 : (-(l : ℤ) < 2 * (q w).1 ∧ 2 * (q w).1 ≤ l) ∧ -(l : ℤ) < 2 * (q w).2 ∧
        2 * (q w).2 ≤ l := by
      have h3 := (w.1 - a.1).valMinAbs_mem_Ioc
      have h4 := (w.2 - a.2).valMinAbs_mem_Ioc
      rw [Set.mem_Ioc] at h3 h4
      rw [hq]
      dsimp only
      omega
    rw [torusLift, ite_eq_left h2, h1]
  have hrange : ∀ y, torusLift sg a ψ y ≠ 0 → y ∈ Set.range q := fun y hy => ⟨_, hsupp y hy⟩
  refine ⟨h1, hsupp, hval, ?_, fun P _ => ?_⟩
  · refine lift_memℓp.2 (summable_of_hasFiniteSupport ?_)
    refine (Set.finite_range q).subset fun y hy => hrange y fun h0 => hy ?_
    simp [h0]
  · rw [← hinj.tsum_eq, tsum_fintype]
    · refine Finset.sum_congr rfl fun w _ => ?_
      have h5 : ‖stagger sg (q w)‖ = 1 := by
        unfold stagger
        split_ifs <;> simp
      rw [hval, norm_mul, h5, one_mul]
    · intro y hy
      refine hrange y fun h0 => hy ?_
      simp [h0]

/-- The alternating sign is multiplicative. -/
private lemma lift_stagger (sg : ℝ) (x b : Plane) :
    stagger sg (x + b) = stagger sg b * stagger sg x := by
  unfold stagger
  by_cases h : sg = -1
  · have e : (x + b).1 + (x + b).2 = (x.1 + x.2) + (b.1 + b.2) := by
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    rw [e]
    generalize x.1 + x.2 = m
    generalize b.1 + b.2 = n
    have e' : Odd (m + n) ↔ (Odd m ↔ ¬ Odd n) := by rw [Int.odd_add, Int.not_odd_iff_even]
    by_cases h1 : Odd m <;> by_cases h2 : Odd n <;> simp [h, e', h1, h2]
  · simp [h]

/-- The least periodic distance to the origin is the size of the representative. -/
private lemma lift_cyclic {l : ℕ} [NeZero l] (x : ZMod l) :
    cyclicDist x 0 = x.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, sub_zero, zero_sub]
  by_cases h : x = 0
  · simp [h]
  · have : NeZero x := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero]

/-- Two points of one part of a lift have the same displacement from the centred lift, in one
coordinate. -/
private lemma lift_part {l : ℕ} [NeZero l] {R R' : ℕ} (hl : 2 * R + 2 * R' < l) {a w w' : ZMod l}
    {z : ℤ} (h1 : w.valMinAbs.natAbs ≤ R) (h2 : w'.valMinAbs.natAbs ≤ R)
    (h3 : ((w - a).valMinAbs - z).natAbs ≤ R') (h4 : ((w' - a).valMinAbs - z).natAbs ≤ R') :
    (w - a).valMinAbs - w.valMinAbs = (w' - a).valMinAbs - w'.valMinAbs := by
  rw [← sub_eq_zero]
  refine Int.eq_zero_of_abs_lt_dvd (m := l) ?_ ?_
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, ZMod.coe_valMinAbs]
    ring
  · rw [Int.abs_eq_natAbs]
    omega

end

/-- The condition of (5.8) [pt:shape] is invariant under lattice translations. -/
theorem nearSet_shift {h₀ τ₀ h ε : ℝ} (hτ₀ : 0 < τ₀) (hh : 0 < h) (g : Plane → ℂ) (a : Plane) :
    NearSet h₀ τ₀ h ε (fun y => g (y + a)) ↔ NearSet h₀ τ₀ h ε g := by
  obtain ⟨r, M, hr, hM, hs, hiff, -⟩ := lift_data h₀ hτ₀ hh
  have key : ∀ (u : Plane → ℂ) (b : Plane), NearSet h₀ τ₀ h ε u →
      NearSet h₀ τ₀ h ε (fun y => u (y + b)) := by
    intro u b hu
    obtain ⟨P, hP, hd⟩ := (hiff _ _).1 hu
    refine (hiff _ _).2 ⟨_, hs P hP b, le_of_eq_of_le ?_ hd⟩
    simp only [lift_step_shift hr.ne']
    exact MeasureTheory.eLpNorm_comp_measurePreserving
      ((lift_step_aesm r u).sub (hM P hP).1.aestronglyMeasurable) (lift_mp (r * b.1, r * b.2))
  refine ⟨fun h1 => ?_, key g a⟩
  have h2 := key _ (-a) h1
  simpa only [neg_add_cancel_right] using h2

/-- The distance of (5.8) [pt:shape] is Lipschitz with constant one in `ℓ²`. -/
theorem nearSet_close {h₀ τ₀ h ε δ : ℝ} (hτ₀ : 0 < τ₀) (hh : 0 < h) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {g g' : Plane → ℂ} (hg : Memℓp g 2) (hg' : Memℓp g' 2)
    (hd : mass (fun x => g' x - g x) ≤ δ ^ 2) (hn : NearSet h₀ τ₀ h ε g) :
    NearSet h₀ τ₀ h (ε + δ) g' := by
  obtain ⟨r, M, hr, hM, -, hiff, -⟩ := lift_data h₀ hτ₀ hh
  obtain ⟨P, hP, h1⟩ := (hiff _ _).1 hn
  refine (hiff _ _).2 ⟨P, hP, ?_⟩
  have e : (fun x => stepFun r g' x - P x) =
      (fun x => stepFun r g x - P x) + stepFun r (fun y => g' y - g y) := by
    funext x
    rw [Pi.add_apply, lift_step_sub]
    ring
  rw [e, abs_of_nonneg (add_nonneg hε hδ), ENNReal.ofReal_add hε hδ]
  refine (MeasureTheory.eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · rwa [abs_of_nonneg hε] at h1
  · refine (lift_step hr (hg'.sub hg)).trans_le ?_
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨hδ, hd⟩)

set_option linter.unusedVariables false in
/-- The minimizers at a limit point `(h₀, τ₀)` are uniformly tight up to translations: a vector
within `ε` of one of them has mass at most `(ε + η)²` outside one ball, whose radius depends on `η`
and the mesh only. Consequence of Lemma 14 [pt:compact]. -/
theorem nearSet_tight {h₀ τ₀ h η : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hh : 0 < h)
    (hη : 0 < η) : ∃ R : ℕ, ∀ ε : ℝ, 0 ≤ ε → ∀ g : Plane → ℂ, Memℓp g 2 → NearSet h₀ τ₀ h ε g →
      ∃ z : Plane, ∑' y, (if R < planeDist y z then ‖g y‖ ^ 2 else 0) ≤ (ε + η) ^ 2 := by
  obtain ⟨r, M, hr, hM, -, hiff, hc⟩ := lift_data h₀ hτ₀ hh
  obtain ⟨ρ, hρ⟩ := lift_tight (fun P hP => (hM P hP).1) (hc hh₀) hη
  refine ⟨⌈ρ / r⌉₊, fun ε hε g hg hn => ?_⟩
  obtain ⟨P, hP, h1⟩ := (hiff _ _).1 hn
  rw [abs_of_nonneg hε] at h1
  obtain ⟨c, h2⟩ := hρ P hP
  set z : Plane := (⌊c.1 / r⌋, ⌊c.2 / r⌋) with hz
  set g₁ : Plane → ℂ := fun y => if ⌈ρ / r⌉₊ < planeDist y z then g y else 0 with hg₁
  have e1 : ∀ y, ‖g₁ y‖ ^ 2 = if ⌈ρ / r⌉₊ < planeDist y z then ‖g y‖ ^ 2 else 0 := fun y => by
    simp only [hg₁]
    split_ifs <;> simp
  have hg1 : Memℓp g₁ 2 := lift_memℓp.2 ((lift_memℓp.1 hg).of_nonneg_of_le
    (fun _ => by positivity) fun y => by
      rw [e1]
      split_ifs <;> simp)
  refine ⟨z, ?_⟩
  have e2 : ∑' y, (if ⌈ρ / r⌉₊ < planeDist y z then ‖g y‖ ^ 2 else 0) = mass g₁ :=
    tsum_congr fun y => (e1 y).symm
  rw [e2]
  -- the cells far from the centre lie outside the ball
  have hcell : ∀ x ∈ Metric.closedBall c (ρ : ℝ), stepFun r g₁ x = 0 := by
    intro x hx
    have h3 : ¬ ⌈ρ / r⌉₊ < planeDist (⌊x.1 / r⌋, ⌊x.2 / r⌋) z := by
      have hle : (ρ : ℝ) / r ≤ ⌈(ρ : ℝ) / r⌉₊ := Nat.le_ceil _
      have one : ∀ s t : ℝ, |s - t| ≤ ρ → (⌊s / r⌋ - ⌊t / r⌋).natAbs ≤ ⌈(ρ : ℝ) / r⌉₊ := by
        intro s t hst
        have h4 : |s / r - t / r| ≤ ⌈(ρ : ℝ) / r⌉₊ := by
          rw [← sub_div, abs_div, abs_of_pos hr]
          exact (div_le_div_of_nonneg_right hst hr.le).trans hle
        obtain ⟨h5, h6⟩ := abs_le.1 h4
        have h7 : ⌊s / r⌋ < ⌊t / r⌋ + ⌈(ρ : ℝ) / r⌉₊ + 1 := by
          have : (⌊s / r⌋ : ℝ) < ⌊t / r⌋ + ⌈(ρ : ℝ) / r⌉₊ + 1 := by
            linarith [Int.floor_le (s / r), Int.lt_floor_add_one (t / r)]
          exact_mod_cast this
        have h8 : ⌊t / r⌋ < ⌊s / r⌋ + ⌈(ρ : ℝ) / r⌉₊ + 1 := by
          have : (⌊t / r⌋ : ℝ) < ⌊s / r⌋ + ⌈(ρ : ℝ) / r⌉₊ + 1 := by
            linarith [Int.floor_le (t / r), Int.lt_floor_add_one (s / r)]
          exact_mod_cast this
        omega
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hx
      exact not_lt.2 (max_le (one _ _ hx.1) (one _ _ hx.2))
    simp only [stepFun, hg₁, ite_eq_right h3, zero_div]
  have hpt : ∀ x, ‖stepFun r g₁ x‖ ≤ ‖stepFun r g x‖ := fun x => by
    simp only [stepFun, hg₁, norm_div]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_div]
      positivity
  set B : Set (ℝ × ℝ) := (Metric.closedBall c (ρ : ℝ))ᶜ with hB
  have h3 : MeasureTheory.eLpNorm (stepFun r g₁) 2 MeasureTheory.volume =
      MeasureTheory.eLpNorm (stepFun r g₁) 2 (MeasureTheory.volume.restrict B) := by
    have h4 : B.indicator (stepFun r g₁) = stepFun r g₁ := by
      funext x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hcell x (by simpa [hB] using hx)]
    conv_lhs => rw [← h4]
    exact MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict
      (Metric.isClosed_closedBall.measurableSet.compl.nullMeasurableSet)
  have h4 : MeasureTheory.eLpNorm (stepFun r g₁) 2 MeasureTheory.volume ≤
      ENNReal.ofReal (ε + η) := by
    rw [h3]
    refine (MeasureTheory.eLpNorm_mono (lift_step_aesm r g₁).restrict hpt).trans ?_
    have e : stepFun r g = (fun x => stepFun r g x - P x) + P := by
      funext x
      simp
    rw [e]
    refine (MeasureTheory.eLpNorm_add_le one_le_two).trans ?_
    rw [ENNReal.ofReal_add hε hη.le]
    exact add_le_add ((MeasureTheory.eLpNorm_mono_measure _
      MeasureTheory.Measure.restrict_le_self).trans h1) h2
  rw [lift_step hr hg1, ENNReal.ofReal_le_ofReal_iff (add_nonneg hε hη.le)] at h4
  exact (Real.sqrt_le_iff.1 h4).2

/-- On a large torus, if a unit function has little mass far from the origin and some lift is within
`γ² / 48` of the set of minimizers, then the lift centred at the origin is within `γ`. The side
depends on the radius `R` and on the mesh. For the profile clause on the plane, §6.1 [ext:5.1]. -/
theorem nearSet_lift {h₀ τ₀ h γ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hh : 0 < h)
    (hγ : 0 < γ) (sg : ℝ) (R : ℕ) : ∃ l₀ : ℕ, ∀ (l : ℕ) [NeZero l], l₀ ≤ l → ∀ ψ : Site l → ℂ,
      ∑ y, ‖ψ y‖ ^ 2 = 1 → torusTail R ψ ≤ (γ ^ 2 / 48) ^ 2 →
      (∃ a, NearSet h₀ τ₀ h (γ ^ 2 / 48) (torusLift sg a ψ)) →
        NearSet h₀ τ₀ h γ (torusLift sg 0 ψ) := by
  rcases le_total 2 γ with hγ2 | hγ2
  · -- a tolerance of at least two is trivial for unit vectors
    refine ⟨0, fun l _ _ ψ hψ _ ⟨a, ha⟩ => ?_⟩
    obtain ⟨-, -, -, hv, hvs⟩ := lift_sum sg 0 ψ rfl
    obtain ⟨r, M, hr, hM, -, hiff, -⟩ := lift_data h₀ hτ₀ hh
    obtain ⟨P, hP, -⟩ := (hiff _ _).1 ha
    have hm : mass (torusLift sg 0 ψ) = 1 := by simpa [mass, hψ] using hvs fun _ => True
    refine (hiff _ _).2 ⟨P, hP, (MeasureTheory.eLpNorm_sub_le
      (f := stepFun r (torusLift sg 0 ψ)) (g := P) one_le_two).trans ?_⟩
    rw [lift_step hr hv, lift_norm_eq (hM P hP).1, hm, (hM P hP).2,
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_one]
    exact ENNReal.ofReal_le_ofReal (by rw [abs_of_pos hγ]; linarith)
  set ε : ℝ := γ ^ 2 / 48 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 12 := by rw [hε]; nlinarith
  have hεγ : 6 * ε ≤ γ := by rw [hε]; nlinarith
  obtain ⟨R', hR'⟩ := nearSet_tight hh₀ hh₀' hτ₀ hh hε0
  refine ⟨2 * R + 2 * R' + 1, fun l _ hl ψ hψ htail ⟨a, ha⟩ => ?_⟩
  set q : Site l → Plane := fun w => ((w.1 - a.1).valMinAbs, (w.2 - a.2).valMinAbs) with hq
  set p : Site l → Plane := fun w =>
    ((w.1 - (0 : Site l).1).valMinAbs, (w.2 - (0 : Site l).2).valMinAbs) with hp
  obtain ⟨hq1, hq2, hq3, hu, hus⟩ := lift_sum sg a ψ hq
  obtain ⟨hp1, hp2, hp3, hv, hvs⟩ := lift_sum sg 0 ψ hp
  set u := torusLift sg a ψ with hudef
  set v := torusLift sg 0 ψ with hvdef
  obtain ⟨z, hz⟩ := hR' ε hε0.le u hu ha
  -- the sites that are lost: outside the ball of the minimizer, or far from the origin
  set bad : Site l → Prop := fun w => R' < planeDist (q w) z ∨ R < torusDist w 0 with hbad
  classical
  set β : ℝ := ∑ w, if bad w then ‖ψ w‖ ^ 2 else 0 with hβ
  have hβ5 : β ≤ 5 * ε ^ 2 := by
    rw [hus fun y => R' < planeDist y z] at hz
    have h1 : β ≤ (∑ w, if R' < planeDist (q w) z then ‖ψ w‖ ^ 2 else 0) + torusTail R ψ := by
      rw [torusTail, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have h0 : 0 ≤ ‖ψ w‖ ^ 2 := by positivity
      by_cases h1 : R' < planeDist (q w) z <;> by_cases h2 : R < torusDist w 0 <;>
        simp [hbad, h1, h2]
    linarith
  obtain ⟨w₀, hw₀⟩ : ∃ w, ¬ bad w := by
    by_contra H
    push Not at H
    have h1 : β = 1 := by rw [← hψ]; exact Finset.sum_congr rfl fun w _ => ite_eq_left (H w)
    nlinarith
  set b : Plane := q w₀ - p w₀ with hb
  have hgood : ∀ w, ¬ bad w → q w = p w + b := by
    intro w hw
    simp only [hbad, not_or, not_lt, planeDist, torusDist, max_le_iff, Prod.fst_zero,
      Prod.snd_zero, lift_cyclic] at hw hw₀
    have e1 := lift_part (R := R) (R' := R') (by omega) hw.2.1 hw₀.2.1 hw.1.1 hw₀.1.1
    have e2 := lift_part (R := R) (R' := R') (by omega) hw.2.2 hw₀.2.2 hw.1.2 hw₀.1.2
    simp only [hb, hq, hp, Prod.fst_zero, Prod.snd_zero, sub_zero]
    exact Prod.ext (by simp only [Prod.fst_add, Prod.fst_sub]; omega)
      (by simp only [Prod.snd_add, Prod.snd_sub]; omega)
  -- the translate of the lift at `a`, with the constant sign of its part
  set σ : ℂ := stagger sg b with hσ
  have hσ1 : ‖σ‖ = 1 := by
    rw [hσ, stagger]
    split_ifs <;> simp
  have hσ2 : σ * σ = 1 := by
    rw [hσ, stagger]
    split_ifs <;> simp
  obtain ⟨hub, -⟩ := lift_shift_mass hu b
  set g : Plane → ℂ := σ • fun x => u (x + b) with hg
  have hgm : Memℓp g 2 := hub.const_smul σ
  have hgn : NearSet h₀ τ₀ h ε g :=
    (nearSet_measurable hh₀ hτ₀ hε0).2 _ σ hσ1 ((nearSet_shift hτ₀ hh u b).2 ha)
  -- the lost parts of the two lifts
  set site : Site l → Plane → Site l := fun c y => c + ((y.1 : ZMod l), (y.2 : ZMod l)) with hsite
  set V : Plane → ℝ := fun x => if bad (site 0 x) then ‖v x‖ ^ 2 else 0 with hV
  set U : Plane → ℝ := fun x => if bad (site a x) then ‖u x‖ ^ 2 else 0 with hU
  have hVs : Summable V := (lift_memℓp.1 hv).of_nonneg_of_le
    (fun x => by simp only [hV]; split_ifs <;> positivity)
    fun x => by simp only [hV]; split_ifs <;> simp
  have hUs : Summable U := (lift_memℓp.1 hu).of_nonneg_of_le
    (fun x => by simp only [hU]; split_ifs <;> positivity)
    fun x => by simp only [hU]; split_ifs <;> simp
  have hVβ : ∑' x, V x = β := by
    rw [hvs fun x => bad (site 0 x), hβ]
    exact Finset.sum_congr rfl fun w _ => by simp only [hsite, hp1]
  have hUβ : ∑' x, U (x + b) = β := by
    refine ((Equiv.addRight b).tsum_eq U).trans ?_
    rw [hus fun x => bad (site a x), hβ]
    exact Finset.sum_congr rfl fun w _ => by simp only [hsite, hq1]
  have hUbs : Summable fun x => U (x + b) := (Equiv.addRight b).summable_iff.2 hUs
  have hpt : ∀ x, ‖v x - g x‖ ^ 2 ≤ 2 * V x + 2 * U (x + b) := by
    intro x
    have hU0 : 0 ≤ U (x + b) := by simp only [hU]; split_ifs <;> positivity
    have hV0 : 0 ≤ V x := by simp only [hV]; split_ifs <;> positivity
    have hgx : g x = σ * u (x + b) := by rw [hg, Pi.smul_apply, smul_eq_mul]
    by_cases hx : ∃ w, ¬ bad w ∧ p w = x
    · -- both lifts take the same value
      obtain ⟨w, hw, rfl⟩ := hx
      have h1 : v (p w) - g (p w) = 0 := by
        rw [hgx, ← hgood w hw, hq3, hp3, hgood w hw, lift_stagger, ← hσ, ← mul_assoc,
          ← mul_assoc, hσ2, one_mul, sub_self]
      rw [h1, norm_zero]
      linarith
    · have h1 : ‖v x‖ ^ 2 ≤ V x := by
        by_cases h0 : v x = 0
        · rw [h0, norm_zero]
          simpa using hV0
        · have h2 : bad (site 0 x) := by
            by_contra h3
            exact hx ⟨_, h3, hp2 x h0⟩
          simp only [hV, ite_eq_left h2, le_refl]
      have h2 : ‖g x‖ ^ 2 ≤ U (x + b) := by
        rw [hgx, norm_mul, hσ1, one_mul]
        by_cases h0 : u (x + b) = 0
        · rw [h0, norm_zero]
          simpa using hU0
        · have h2 : bad (site a (x + b)) := by
            by_contra h3
            exact hx ⟨_, h3, add_right_cancel ((hgood _ h3).symm.trans (hq2 _ h0))⟩
          simp only [hU, ite_eq_left h2, le_refl]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v x) (g x)) 2
      nlinarith [sq_nonneg (‖v x‖ - ‖g x‖)]
  have hmass : mass (fun x => v x - g x) ≤ (γ - ε) ^ 2 := by
    have h1 : mass (fun x => v x - g x) ≤ ∑' x, (2 * V x + 2 * U (x + b)) :=
      (lift_memℓp.1 (hv.sub hgm)).tsum_le_tsum hpt ((hVs.mul_left 2).add (hUbs.mul_left 2))
    rw [(hVs.mul_left 2).tsum_add (hUbs.mul_left 2), tsum_mul_left, tsum_mul_left, hVβ, hUβ] at h1
    nlinarith
  have h1 := nearSet_close hτ₀ hh hε0.le (by linarith) hgm hv hmass hgn
  rwa [add_sub_cancel] at h1

end AndersonEdge
