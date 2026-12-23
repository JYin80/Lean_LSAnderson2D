module

public import Anderson2D.Plane.Construct
public import Anderson2D.Plane.Column
public import Anderson2D.Plane.Atom

/-!
# No atom at a fixed energy

At every fixed energy the diagonal spectral measure of the plane operator has no atom almost surely,
by averaging over the potential at one site, §3 [sec:spectral].
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace Anderson2D

open ProbabilityTheory
open scoped NNReal

/-! ### Resolvent entries -/

/-- The resolvent entry `G_yx(z)` of the plane operator, the Stieltjes transform of `μ_yx`. -/
def reset_entry (M : ℝ) (ω : Plane → ℝ) (z : ℂ) (y x : Plane) : ℂ :=
  (spectralKernel M ω y x).integral (fun v : ℝ => ((v : ℂ) - z)⁻¹) (ContinuousLinearMap.mul ℝ ℂ)

/-- The entries `y ↦ G_yx(z)` form the resolvent column at `x`. -/
theorem reset_isResolventColumn (M : ℝ) (ω : Plane → ℝ) {z : ℂ} (hz : z.im ≠ 0) (x : Plane) :
    IsResolventColumn M ω z x fun y => reset_entry M ω z y x :=
  isSpectralKernel_spectralKernel M ω x z hz

/-- The column has positive `ℓ²` norm, and `Im z · ‖G(z)δ_x‖² = Im G_xx(z)`. -/
private theorem entry_tsum_pos (M : ℝ) (ω : Plane → ℝ) {z : ℂ} (hz : z.im ≠ 0) (x : Plane) :
    (Summable fun y => ‖reset_entry M ω z y x‖ ^ 2) ∧ 0 < ∑' y, ‖reset_entry M ω z y x‖ ^ 2 ∧
      z.im * ∑' y, ‖reset_entry M ω z y x‖ ^ 2 = (reset_entry M ω z x x).im := by
  have hg := reset_isResolventColumn M ω hz x
  have hs : Summable fun y => ‖reset_entry M ω z y x‖ ^ 2 := by
    simpa using hg.1.summable (by norm_num)
  have hne : ∃ y, reset_entry M ω z y x ≠ 0 := by
    by_contra! h
    have h2 := hg.2 x
    simp [planeApply, h] at h2
  obtain ⟨y, hy⟩ := hne
  exact ⟨hs, hs.tsum_pos (fun _ => sq_nonneg _) y (by positivity), hg.im_mul_tsum⟩

/-- `Im(-1/G_xx(z)) ≥ Im z` in the upper half plane, and `Im G_xx(z) > 0`; here `-1/G_xx(z)` is the
function `k_x(z)` of §3 [sec:spectral] minus the potential at `x`. -/
theorem reset_im_pos (M : ℝ) (ω : Plane → ℝ) {z : ℂ} (hz : 0 < z.im) (x : Plane) :
    0 < (reset_entry M ω z x x).im ∧ z.im ≤ (-(reset_entry M ω z x x)⁻¹).im := by
  obtain ⟨hs, hpos, h1⟩ := entry_tsum_pos M ω hz.ne' x
  have him : 0 < (reset_entry M ω z x x).im := by rw [← h1]; positivity
  have hx : ‖reset_entry M ω z x x‖ ^ 2 ≤ ∑' y, ‖reset_entry M ω z y x‖ ^ 2 :=
    hs.le_tsum x fun _ _ => sq_nonneg _
  have h0 : reset_entry M ω z x x ≠ 0 := fun h => by simp [h] at him
  refine ⟨him, ?_⟩
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg, Complex.normSq_eq_norm_sq,
    le_div_iff₀ (by positivity), ← h1]
  exact mul_le_mul_of_nonneg_left hx hz.le

/-! ### The rank-one formula -/

/-- `1 + t G_xx(z) ≠ 0` for real `t` and nonreal `z`. -/
theorem reset_denom_ne_zero (M : ℝ) (ω : Plane → ℝ) {z : ℂ} (hz : z.im ≠ 0) (x : Plane) (t : ℝ) :
    1 + (t : ℂ) * reset_entry M ω z x x ≠ 0 := by
  obtain ⟨-, hpos, h1⟩ := entry_tsum_pos M ω hz x
  have him : (reset_entry M ω z x x).im ≠ 0 := by
    rw [← h1]
    exact mul_ne_zero hz hpos.ne'
  intro h
  have h1 := congrArg Complex.im h
  rw [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul, Complex.zero_im] at h1
  have ht : t = 0 := (mul_eq_zero.mp h1).resolve_right him
  simp [ht] at h

/-- Rank-one formula, §3 [sec:spectral]: with the potential variable at `x` equal to `s`,
`G_yx = G⁰_yx/(1 + (s/√M) G⁰_xx)`, where `G⁰` is the resolvent with the potential at `x` reset
to `0`. -/
theorem reset_rankOne (M : ℝ) (ω : Plane → ℝ) {z : ℂ} (hz : z.im ≠ 0) (x : Plane) (s : ℝ)
    (y : Plane) :
    reset_entry M (Function.update ω x s) z y x =
      reset_entry M (Function.update ω x 0) z y x /
        (1 + ((s / Real.sqrt M : ℝ) : ℂ) * reset_entry M (Function.update ω x 0) z x x) := by
  have hd := reset_denom_ne_zero M (Function.update ω x 0) hz x (s / Real.sqrt M)
  have h0 := reset_isResolventColumn M (Function.update ω x 0) hz x
  set g : Plane → ℂ := fun y => reset_entry M (Function.update ω x 0) z y x with hg
  set c : ℂ := (1 + ((s / Real.sqrt M : ℝ) : ℂ) * g x)⁻¹ with hc
  have hcg : c * (1 + ((s / Real.sqrt M : ℝ) : ℂ) * g x) = 1 := inv_mul_cancel₀ hd
  have h1 : IsResolventColumn M (Function.update ω x s) z x (c • g) := by
    refine ⟨h0.1.const_smul c, fun w => ?_⟩
    have h2 := h0.2 w
    by_cases hw : w = x
    · subst hw
      simp only [planeApply, Function.update_self, Pi.smul_apply, smul_eq_mul, ite_true,
        zero_div, Complex.ofReal_zero, zero_mul, add_zero] at h2 ⊢
      linear_combination c * h2 + hcg
    · simp only [planeApply, Function.update_of_ne hw, Pi.smul_apply, smul_eq_mul,
        ite_eq_right hw] at h2 ⊢
      linear_combination c * h2
  have h2 := congrFun ((reset_isResolventColumn M (Function.update ω x s) hz x).unique hz h1) y
  rw [h2, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The kernel of the reset sample does not depend on the potential at `x`. -/
theorem reset_spectralKernel_update (M : ℝ) (ω : Plane → ℝ) (x : Plane) (s : ℝ) :
    spectralKernel M (Function.update (Function.update ω x s) x 0) =
      spectralKernel M (Function.update ω x 0) := by
  rw [Function.update_idem]

/-! ### Resampling one coordinate -/

/-- Replacing the coordinate at `x` by an independent standard Gaussian preserves the law of the
plane sample. -/
theorem reset_measurePreserving (x : Plane) :
    MeasurePreserving (fun p : (Plane → ℝ) × ℝ => Function.update p.1 x p.2)
      (planeLaw.prod (gaussianReal 0 1)) planeLaw := by
  have hm : Measurable fun p : (Plane → ℝ) × ℝ => Function.update p.1 x p.2 := measurable_update'
  refine ⟨hm, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpre : (fun p : (Plane → ℝ) × ℝ => Function.update p.1 x p.2) ⁻¹' (s : Set Plane).pi t =
      ((s.erase x : Finset Plane) : Set Plane).pi t ×ˢ (if x ∈ s then t x else Set.univ) := by
    ext ⟨ω, r⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · refine fun h => ⟨fun i hi => ?_, ?_⟩
      · have := h i hi.2
        rwa [Function.update_of_ne hi.1] at this
      · split_ifs with hx
        · simpa using h x hx
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases hix : i = x
      · subst hix
        simpa [hi] using h2
      · rw [Function.update_of_ne hix]
        exact h1 i ⟨hix, hi⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i), hpre, Measure.prod_prod,
    planeLaw, Measure.infinitePi_pi _ fun i _ => ht i]
  split_ifs with hx
  · exact Finset.prod_erase_mul s _ hx
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hx]

/-- A measurable property that holds, for every sample, for almost every value of the potential at
`x` holds almost surely. -/
theorem reset_ae_of_forall_ae (x : Plane) {p : (Plane → ℝ) → Prop}
    (hp : MeasurableSet {ω | p ω})
    (h : ∀ ω, ∀ᵐ s ∂gaussianReal 0 1, p (Function.update ω x s)) : ∀ᵐ ω ∂planeLaw, p ω := by
  have hP := reset_measurePreserving x
  rw [← hP.map_eq, ae_map_iff hP.measurable.aemeasurable hp]
  have hprob : IsProbabilityMeasure planeLaw := by unfold planeLaw; infer_instance
  exact (Measure.ae_prod_iff_ae_ae (hP.measurable hp)).2 (Eventually.of_forall h)

/-! ### Measurability -/

/-- The resolvent entries at height `η` are jointly measurable in the energy and the sample. -/
theorem reset_measurable_entry (M : ℝ) {η : ℝ} (hη : η ≠ 0) (y x : Plane) :
    Measurable fun p : ℝ × (Plane → ℝ) =>
      reset_entry M p.2 ((p.1 : ℂ) + (η : ℂ) * Complex.I) y x := by
  have hz : ∀ e : ℝ, ((e : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := fun e => by simpa using hη
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (e : ℝ) (ω : Plane → ℝ) => reset_entry M ω ((e : ℂ) + (η : ℂ) * Complex.I) y x)
    (fun ω => ?_) fun e => construct_measurable_integral M (construct_stieltjes (hz e)) x y
  refine continuous_iff_continuousAt.2 fun e => ?_
  refine VectorMeasure.tendsto_integral_filter_of_dominated_convergence (fun _ => |η|⁻¹)
    (Eventually.of_forall fun e' => (construct_stieltjes (hz e')).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun e' => Eventually.of_forall fun v => ?_) (integrable_const _)
    (Eventually.of_forall fun v => ?_)
  · have h1 : |η| ≤ ‖(v : ℂ) - ((e' : ℂ) + (η : ℂ) * Complex.I)‖ := by
      simpa using Complex.abs_im_le_norm ((v : ℂ) - ((e' : ℂ) + (η : ℂ) * Complex.I))
    rw [norm_inv]
    exact inv_anti₀ (abs_pos.2 hη) h1
  · have hne : (v : ℂ) - ((e : ℂ) + (η : ℂ) * Complex.I) ≠ 0 := fun h => hη <| by
      simpa using congrArg Complex.im h
    have hc : Continuous fun e' : ℝ => (v : ℂ) - ((e' : ℂ) + (η : ℂ) * Complex.I) := by fun_prop
    exact hc.continuousAt.inv₀ hne

/-- The atoms `μ_yx{e}` are jointly measurable in the energy and the sample. -/
theorem reset_measurable_atom (M : ℝ) (y x : Plane) :
    Measurable fun p : ℝ × (Plane → ℝ) => spectralKernel M p.2 y x {p.1} := by
  have hη : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  exact measurable_of_tendsto_metrizable
    (fun n => (reset_measurable_entry M (hη n).ne' y x).const_mul
      (-(Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))))
    (tendsto_pi_nhds.2 fun p => ComplexMeasure.tendsto_resolvent_atom (spectralKernel M p.2 y x)
      p.1 hη tendsto_one_div_add_atTop_nhds_zero_nat)

/-! ### Averaging over the potential at one site -/

/-- The standard Gaussian density is at most `1/√(2π)`. -/
private theorem gaussianPDF_le (s : ℝ) :
    gaussianPDF 0 1 s ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have := sq_nonneg s
  linarith

/-- The Poisson bound of §3 [sec:spectral]: for every sample, every energy and every height, the
mean of `Im G_xx(e + iη)` over the potential at `x` is at most `√(πM/2)`, that is `π` times the
supremum of the density of the potential. -/
theorem reset_lintegral_im_le {M : ℝ} (hM : 0 < M) (ω : Plane → ℝ) (x : Plane) (e : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∫⁻ s, ENNReal.ofReal (reset_entry M (Function.update ω x s)
        ((e : ℂ) + (η : ℂ) * Complex.I) x x).im ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (Real.sqrt (Real.pi * M / 2)) := by
  set z : ℂ := (e : ℂ) + (η : ℂ) * Complex.I with hz
  have hzim : 0 < z.im := by simpa [hz] using hη
  obtain ⟨him, hk⟩ := reset_im_pos M (Function.update ω x 0) hzim x
  set G : ℂ := reset_entry M (Function.update ω x 0) z x x with hG
  set k : ℂ := -G⁻¹ with hkdef
  have hG0 : G ≠ 0 := fun h => by simp [h] at him
  have hkpos : 0 < k.im := hzim.trans_le hk
  have hr : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  set γ : ℝ≥0 := ⟨Real.sqrt M * k.im, by positivity⟩ with hγ
  have hγ0 : γ ≠ 0 := by
    rw [Ne, ← NNReal.coe_eq_zero]
    exact (mul_pos hr hkpos).ne'
  have hform : ∀ s : ℝ, (reset_entry M (Function.update ω x s) z x x).im =
      Real.pi * Real.sqrt M * cauchyPDFReal (Real.sqrt M * k.re) γ s := fun s => by
    have h1 : reset_entry M (Function.update ω x s) z x x =
        (((s / Real.sqrt M : ℝ) : ℂ) - k)⁻¹ := by
      have hd := reset_denom_ne_zero M (Function.update ω x 0) hzim.ne' x (s / Real.sqrt M)
      rw [reset_rankOne M ω hzim.ne' x s x, ← hG, hkdef, sub_neg_eq_add, div_eq_iff hd, ← hG,
        show 1 + ((s / Real.sqrt M : ℝ) : ℂ) * G = (((s / Real.sqrt M : ℝ) : ℂ) + G⁻¹) * G by
          rw [add_mul, inv_mul_cancel₀ hG0, add_comm], inv_mul_cancel_left₀]
      intro h
      apply hd
      rw [← hG, show 1 + ((s / Real.sqrt M : ℝ) : ℂ) * G =
        (((s / Real.sqrt M : ℝ) : ℂ) + G⁻¹) * G by
          rw [add_mul, inv_mul_cancel₀ hG0, add_comm], h, zero_mul]
    have hq : 0 < (s / Real.sqrt M - k.re) ^ 2 + k.im ^ 2 := by positivity
    rw [h1, Complex.inv_im, Complex.normSq_apply, cauchyPDFReal_def]
    simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re, zero_sub,
      neg_neg]
    have hγc : (γ : ℝ) = Real.sqrt M * k.im := rfl
    have h2 : (s - Real.sqrt M * k.re) ^ 2 + (γ : ℝ) ^ 2 =
        Real.sqrt M ^ 2 * ((s / Real.sqrt M - k.re) ^ 2 + k.im ^ 2) := by
      rw [hγc]; field_simp
    rw [h2, hγc, show (s / Real.sqrt M - k.re) * (s / Real.sqrt M - k.re) + -k.im * -k.im =
      (s / Real.sqrt M - k.re) ^ 2 + k.im ^ 2 by ring]
    field_simp
  have hform' : ∀ s : ℝ, ENNReal.ofReal (reset_entry M (Function.update ω x s) z x x).im =
      ENNReal.ofReal (Real.pi * Real.sqrt M) * cauchyPDF (Real.sqrt M * k.re) γ s := fun s => by
    rw [hform, ENNReal.ofReal_mul (by positivity), cauchyPDF_def]
  simp only [hform']
  rw [lintegral_const_mul _ (measurable_cauchyPDF _ _),
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
      (measurable_cauchyPDF _ _)]
  calc _ ≤ ENNReal.ofReal (Real.pi * Real.sqrt M) *
        ∫⁻ s, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
          cauchyPDF (Real.sqrt M * k.re) γ s := by
        refine mul_le_mul_right (lintegral_mono fun s => ?_) _
        exact mul_le_mul_left (gaussianPDF_le s) _
    _ = ENNReal.ofReal (Real.pi * Real.sqrt M * (Real.sqrt (2 * Real.pi))⁻¹) := by
        rw [lintegral_const_mul _ (measurable_cauchyPDF _ _), lintegral_cauchyPDF_eq_one _ hγ0,
          mul_one, ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        congr 1
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, mul_pow,
          mul_pow, inv_pow, Real.sq_sqrt hM.le, Real.sq_sqrt (by positivity)]
        field_simp

/-- `η Im G_xx(e + iη) → μ_xx{e}` as `η → 0⁺`. -/
theorem reset_tendsto_atom (M : ℝ) (ω : Plane → ℝ) (x : Plane) (e : ℝ) {η : ℕ → ℝ}
    (hη : ∀ n, 0 < η n) (hη0 : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => η n * (reset_entry M ω ((e : ℂ) + (η n : ℂ) * Complex.I) x x).im) atTop
      (𝓝 (spectralKernel M ω x x {e}).re) := by
  refine ((Complex.continuous_re.tendsto _).comp
    (ComplexMeasure.tendsto_resolvent_atom (spectralKernel M ω x x) e hη hη0)).congr fun n => ?_
  change (-(Complex.I * (η n : ℂ)) *
    reset_entry M ω ((e : ℂ) + (η n : ℂ) * Complex.I) x x).re = _
  simp

/-- The diagonal atom is a nonnegative real, so it vanishes when its real part is not positive. -/
private theorem atom_eq_zero_of_re {M : ℝ} {ω : Plane → ℝ} {x : Plane} {e : ℝ}
    (h : (spectralKernel M ω x x {e}).re ≤ 0) : spectralKernel M ω x x {e} = 0 := by
  rw [(spectralKernel_diag M ω x).2 _ (measurableSet_singleton e)] at h ⊢
  rw [Complex.ofReal_re] at h
  rw [le_antisymm h ENNReal.toReal_nonneg, Complex.ofReal_zero]

/-- Fatou's lemma: if `F n` has positive part of integral at most `C`, `η n → 0⁺` and
`η n F n → a` pointwise, then `a ≤ 0` almost everywhere. -/
private theorem ae_nonpos_of_tendsto {ν : Measure ℝ} {F : ℕ → ℝ → ℝ} {a : ℝ → ℝ} {η : ℕ → ℝ}
    {C : ℝ} (hF : ∀ n, Measurable (F n)) (ha : Measurable a) (hη : ∀ n, 0 < η n)
    (hη0 : Tendsto η atTop (𝓝 0)) (hC : ∀ n, ∫⁻ s, ENNReal.ofReal (F n s) ∂ν ≤ ENNReal.ofReal C)
    (hlim : ∀ s, Tendsto (fun n => η n * F n s) atTop (𝓝 (a s))) : ∀ᵐ s ∂ν, a s ≤ 0 := by
  have hlim' : ∀ s, Tendsto (fun n => ENNReal.ofReal (η n) * ENNReal.ofReal (F n s)) atTop
      (𝓝 (ENNReal.ofReal (a s))) := fun s =>
    (ENNReal.tendsto_ofReal (hlim s)).congr fun n => ENNReal.ofReal_mul (hη n).le
  have hb : Tendsto (fun n => ENNReal.ofReal (η n) * ENNReal.ofReal C) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hη0)
      (b := ENNReal.ofReal C) (Or.inr ENNReal.ofReal_ne_top)
    simpa using h1
  have h0 : ∫⁻ s, ENNReal.ofReal (a s) ∂ν = 0 := by
    refine le_antisymm ?_ zero_le
    calc ∫⁻ s, ENNReal.ofReal (a s) ∂ν =
          ∫⁻ s, liminf (fun n => ENNReal.ofReal (η n) * ENNReal.ofReal (F n s)) atTop ∂ν :=
          lintegral_congr fun s => (hlim' s).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ s, ENNReal.ofReal (η n) * ENNReal.ofReal (F n s) ∂ν) atTop :=
          lintegral_liminf_le fun n => (hF n).ennreal_ofReal.const_mul _
      _ ≤ liminf (fun n => ENNReal.ofReal (η n) * ENNReal.ofReal C) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [lintegral_const_mul _ (hF n).ennreal_ofReal]
          exact mul_le_mul_right (hC n) _
      _ = 0 := hb.liminf_eq
  rw [lintegral_eq_zero_iff ha.ennreal_ofReal] at h0
  filter_upwards [h0] with s hs
  exact ENNReal.ofReal_eq_zero.1 hs

/-- The atom at `e` is measurable in the potential at `x`. -/
private theorem measurable_atom_update (M : ℝ) (ω : Plane → ℝ) (x : Plane) (e : ℝ) :
    Measurable fun s : ℝ => spectralKernel M (Function.update ω x s) x x {e} := by
  have hu : Measurable (Function.update ω x) := measurable_update ω
  have h := (reset_measurable_atom M x x).comp ((measurable_const (a := e)).prodMk hu)
  exact h

/-- The resolvent entry is measurable in the potential at `x`. -/
private theorem measurable_entry_update (M : ℝ) (ω : Plane → ℝ) (x : Plane) (e : ℝ) {η : ℝ}
    (hη : η ≠ 0) : Measurable fun s : ℝ =>
      reset_entry M (Function.update ω x s) ((e : ℂ) + (η : ℂ) * Complex.I) x x := by
  have hu : Measurable (Function.update ω x) := measurable_update ω
  have h := (reset_measurable_entry M hη x x).comp ((measurable_const (a := e)).prodMk hu)
  exact h

/-- For **every** sample and every energy `e`, `μ_xx{e} = 0` for almost every value of the
potential at `x`, §3 [sec:spectral]. -/
theorem reset_atom_ae_eq_zero {M : ℝ} (hM : 0 < M) (ω : Plane → ℝ) (x : Plane) (e : ℝ) :
    ∀ᵐ s ∂gaussianReal 0 1, spectralKernel M (Function.update ω x s) x x {e} = 0 := by
  obtain ⟨η, hη, hη0⟩ : ∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0) :=
    ⟨fun n => 1 / ((n : ℝ) + 1), fun n => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have h := ae_nonpos_of_tendsto (ν := gaussianReal 0 1)
    (F := fun n s => (reset_entry M (Function.update ω x s)
      ((e : ℂ) + (η n : ℂ) * Complex.I) x x).im)
    (a := fun s => (spectralKernel M (Function.update ω x s) x x {e}).re)
    (fun n => Complex.measurable_im.comp (measurable_entry_update M ω x e (hη n).ne'))
    (Complex.measurable_re.comp (measurable_atom_update M ω x e)) hη hη0
    (fun n => reset_lintegral_im_le hM ω x e (hη n))
    fun s => reset_tendsto_atom M (Function.update ω x s) x e hη hη0
  filter_upwards [h] with s hs
  exact atom_eq_zero_of_re hs

end Anderson2D
