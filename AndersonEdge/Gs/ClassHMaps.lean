module

public import AndersonEdge.Gs.ClassH
public import Mathlib.Data.Real.Sign

/-!
# Maps that preserve `H¹(ℝ²)`

Translations, dilations, real and imaginary parts, and the absolute value.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace AndersonEdge

/-! ### Auxiliary statements for the class of (5.3) [pt:action] -/

/-- A test function is in `H¹(ℝ²)`, with its classical gradient: the constant approximating
sequence, for the class of (5.3) [pt:action]. -/
private lemma classHMaps_memH_of_isTest {𝕜 : Type*} [RCLike 𝕜] {φ : ℝ × ℝ → 𝕜} (h : IsTest φ) :
    MemH φ (pd (1, 0) φ) (pd (0, 1) φ) := by
  have hd : ∀ e : ℝ × ℝ, MemLp (pd e φ) 2 := fun e => by
    have hc : Continuous (pd e φ) :=
      (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    exact hc.memLp_of_hasCompactSupport (h.2.fderiv_apply (𝕜 := ℝ) e)
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact ⟨h.1.continuous.memLp_of_hasCompactSupport h.2, hd _, hd _, fun _ => φ, fun _ => h,
    by simp, by simp, by simp⟩

/-- An `L²` norm after a change of variables that multiplies Lebesgue measure by a constant, for
the class of (5.3) [pt:action]. -/
private lemma classHMaps_eLpNorm_comp {𝕜 : Type*} [RCLike 𝕜] {T : ℝ × ℝ → ℝ × ℝ}
    (hT : MeasurableEmbedding T) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hmap : Measure.map T volume = c • volume) (g : ℝ × ℝ → 𝕜) :
    eLpNorm (fun x => g (T x)) 2 = c ^ (1 / 2 : ℝ) * eLpNorm g 2 := by
  change eLpNorm (g ∘ T) 2 volume = _
  rw [← hT.eLpNorm_map_measure, hmap, eLpNorm_smul_measure_of_ne_zero hc]
  simp [smul_eq_mul]

/-- `H¹` is preserved by a change of variables `T` that multiplies Lebesgue measure by a constant
and multiplies the gradient of a test function by `β`. It covers the translations and dilations of
the class of (5.3) [pt:action]. -/
private lemma classHMaps_memH_comp {𝕜 : Type*} [RCLike 𝕜] {f f₁ f₂ : ℝ × ℝ → 𝕜}
    (h : MemH f f₁ f₂) {T : ℝ × ℝ → ℝ × ℝ} (hT : MeasurableEmbedding T) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hc' : c ≠ ∞) (hmap : Measure.map T volume = c • volume) (β : ℝ)
    (htest : ∀ φ : ℝ × ℝ → 𝕜, IsTest φ → IsTest (fun x => φ (T x)))
    (hpd : ∀ φ : ℝ × ℝ → 𝕜, IsTest φ → ∀ e x : ℝ × ℝ,
      pd e (fun y => φ (T y)) x = β • pd e φ (T x)) :
    MemH (fun x => f (T x)) (fun x => β • f₁ (T x)) (fun x => β • f₂ (T x)) := by
  obtain ⟨hf, hf1, hf2, φ, hφ, t0, t1, t2⟩ := h
  have hC : c ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc'
  have hS : ∀ (b : ℝ) (g : ℝ × ℝ → 𝕜),
      eLpNorm (fun x => b • g (T x)) 2 = ‖b‖ₑ * (c ^ (1 / 2 : ℝ) * eLpNorm g 2) := fun b g => by
    rw [← classHMaps_eLpNorm_comp hT hc hmap g]
    exact eLpNorm_const_smul b (fun x => g (T x)) 2 volume
  have hL : ∀ (b : ℝ) (g : ℝ × ℝ → 𝕜), MemLp g 2 → MemLp (fun x => b • g (T x)) 2 := by
    intro b g hg
    rw [memLp_iff, hS]
    exact ENNReal.mul_lt_top eNorm_lt_top (ENNReal.mul_lt_top hC.lt_top hg)
  have hlim : ∀ (b : ℝ) (u : ℕ → ℝ × ℝ → 𝕜) (a : ℝ × ℝ → 𝕜),
      Tendsto (fun n => eLpNorm (u n - a) 2) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun x => b • (u n - a) (T x)) 2) atTop (𝓝 0) := by
    intro b u a t
    have := ENNReal.Tendsto.const_mul (a := ‖b‖ₑ) (ENNReal.Tendsto.const_mul
      (a := c ^ (1 / 2 : ℝ)) t (Or.inr hC)) (Or.inr eNorm_ne_top)
    simp only [mul_zero] at this
    exact this.congr fun n => (hS b _).symm
  have h0 := hL 1 f hf
  simp only [one_smul] at h0
  refine ⟨h0, hL β f₁ hf1, hL β f₂ hf2, fun n x => φ n (T x), fun n => htest _ (hφ n), ?_, ?_, ?_⟩
  · refine (hlim 1 φ f t0).congr fun n => ?_
    simp only [one_smul]
    rfl
  · refine (hlim β _ f₁ t1).congr fun n => congrArg (fun g => eLpNorm g 2 volume) ?_
    funext x
    simp only [Pi.sub_apply, hpd _ (hφ n), smul_sub]
  · refine (hlim β _ f₂ t2).congr fun n => congrArg (fun g => eLpNorm g 2 volume) ?_
    funext x
    simp only [Pi.sub_apply, hpd _ (hφ n), smul_sub]

/-- `H¹` is preserved by a real linear map of the values, applied to the function and to its
gradient, for the class of (5.3) [pt:action]. -/
private lemma classHMaps_memH_clm {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] (L : 𝕜 →L[ℝ] 𝕜')
    {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) :
    MemH (fun x => L (f x)) (fun x => L (f₁ x)) (fun x => L (f₂ x)) := by
  obtain ⟨hf, hf1, hf2, φ, hφ, t0, t1, t2⟩ := h
  have htest : ∀ n, IsTest (fun x => L (φ n x)) := fun n =>
    ⟨L.contDiff.comp (hφ n).1, (hφ n).2.comp_left (g := L) (map_zero L)⟩
  have hpd : ∀ n (e x : ℝ × ℝ), pd e (fun y => L (φ n y)) x = L (pd e (φ n) x) := by
    intro n e x
    have d : HasFDerivAt (φ n) (fderiv ℝ (φ n) x) x :=
      (((hφ n).1.differentiable (by simp)).differentiableAt).hasFDerivAt
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] 𝕜' => A e) (L.hasFDerivAt.comp x d).fderiv
  have hlim : ∀ (u v : ℕ → ℝ × ℝ → 𝕜') (w : ℕ → ℝ × ℝ → 𝕜),
      (∀ n, AEStronglyMeasurable (u n)) → (∀ n x, ‖u n x‖ ≤ ‖L‖ * ‖w n x‖) →
      (∀ n, v n = u n) → Tendsto (fun n => eLpNorm (w n) 2) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (v n) 2) atTop (𝓝 0) := by
    intro u v w hu hle huv t
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖L‖) t
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      fun n => ?_
    dsimp only
    rw [huv n]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hu n) (Eventually.of_forall (hle n)) 2
  have hm : ∀ g : ℝ × ℝ → 𝕜, MemLp g 2 → MemLp (fun x => L (g x)) 2 := fun g hg =>
    L.comp_memLp' hg
  have hdiff : ∀ (u : ℕ → ℝ × ℝ → 𝕜) (a : ℝ × ℝ → 𝕜) (v : ℕ → ℝ × ℝ → 𝕜'),
      (∀ n, MemLp (u n) 2) → MemLp a 2 →
      (∀ n x, v n x = L (u n x)) → Tendsto (fun n => eLpNorm (u n - a) 2) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (v n - fun x => L (a x)) 2) atTop (𝓝 0) := by
    intro u a v hu ha hv t
    refine hlim (fun n x => L ((u n - a) x)) _ (fun n => u n - a)
      (fun n => L.continuous.comp_aestronglyMeasurable
        ((hu n).aestronglyMeasurable.sub ha.aestronglyMeasurable))
      (fun n x => L.le_opNorm _) (fun n => ?_) t
    funext x
    simp [hv]
  have hu : ∀ n, MemLp (φ n) 2 := fun n => (classHMaps_memH_of_isTest (hφ n)).1
  have hu1 : ∀ n, MemLp (pd (1, 0) (φ n)) 2 := fun n => (classHMaps_memH_of_isTest (hφ n)).2.1
  have hu2 : ∀ n, MemLp (pd (0, 1) (φ n)) 2 := fun n => (classHMaps_memH_of_isTest (hφ n)).2.2.1
  exact ⟨hm f hf, hm f₁ hf1, hm f₂ hf2, fun n x => L (φ n x), htest,
    hdiff φ f _ hu hf (fun _ _ => rfl) t0,
    hdiff _ f₁ _ hu1 hf1 (fun n x => hpd n _ x) t1,
    hdiff _ f₂ _ hu2 hf2 (fun n x => hpd n _ x) t2⟩

/-- Dominated convergence in `L²` with a square integrable majorant of the errors, for the class of
(5.3) [pt:action]. -/
private lemma classHMaps_tendsto_of_dominated {F : ℕ → ℝ × ℝ → ℝ} {g b : ℝ × ℝ → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n)) (hg : AEStronglyMeasurable g) (hb : MemLp b 2)
    (hle : ∀ n x, ‖F n x - g x‖ ≤ ‖b x‖)
    (hlim : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => eLpNorm (F n - g) 2) atTop (𝓝 0) := by
  have hm : ∀ n, AEMeasurable (fun x => ‖F n x - g x‖ₑ ^ (2 : ℝ)) := fun n =>
    ((hF n).sub hg).eNorm.pow_const _
  have hfin : ∫⁻ x, ‖b x‖ₑ ^ (2 : ℝ) ≠ ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top hb
    simpa using this.ne
  have hb' : ∀ n, (fun x => ‖F n x - g x‖ₑ ^ (2 : ℝ)) ≤ᵐ[volume] fun x => ‖b x‖ₑ ^ (2 : ℝ) :=
    fun n => Eventually.of_forall fun x =>
      ENNReal.rpow_le_rpow (eNorm_le_iff_norm_le.2 (hle n x)) zero_le_two
  have hl : ∀ᵐ x, Tendsto (fun n => ‖F n x - g x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    have t : Tendsto (fun n => ‖F n x - g x‖ₑ) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hx)
      simpa only [ofReal_norm, ENNReal.ofReal_zero] using this
    simpa [Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y := 2)).tendsto 0).comp t
  have key := tendsto_lintegral_of_dominated_convergence' _ hm hb' hfin hl
  rw [lintegral_zero] at key
  have key' := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp key
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at key'
  refine key'.congr fun n => ?_
  rw [Function.comp_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top ((hF n).sub hg)]
  simp

/-- The class of (5.3) [pt:action] at mesh zero is closed for convergence in `L²` of the function
and of both entries of its gradient. -/
private lemma classHMaps_memH_of_tendsto {f f₁ f₂ : ℝ × ℝ → ℝ} {g g₁ g₂ : ℕ → ℝ × ℝ → ℝ}
    (hf : MemLp f 2) (hf1 : MemLp f₁ 2) (hf2 : MemLp f₂ 2) (hg : ∀ n, MemH (g n) (g₁ n) (g₂ n))
    (t0 : Tendsto (fun n => eLpNorm (g n - f) 2) atTop (𝓝 0))
    (t1 : Tendsto (fun n => eLpNorm (g₁ n - f₁) 2) atTop (𝓝 0))
    (t2 : Tendsto (fun n => eLpNorm (g₂ n - f₂) 2) atTop (𝓝 0)) : MemH f f₁ f₂ := by
  obtain ⟨K, hK, hmem⟩ := memH_closed (𝕜 := ℝ)
  let v : ℕ → PiLp 2 fun _ : Fin 3 => Lp ℝ 2 (volume : Measure (ℝ × ℝ)) := fun n =>
    WithLp.toLp 2 ![(hg n).1.toLp _, (hg n).2.1.toLp _, (hg n).2.2.1.toLp _]
  let w : PiLp 2 fun _ : Fin 3 => Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
    WithLp.toLp 2 ![hf.toLp _, hf1.toLp _, hf2.toLp _]
  have hv : ∀ n, v n ∈ K := fun n => (hmem _).2
    (memH_congr (hg n) (hg n).1.coeFn_toLp.symm (hg n).2.1.coeFn_toLp.symm
      (hg n).2.2.1.coeFn_toLp.symm)
  have t : Tendsto v atTop (𝓝 w) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    fin_cases i
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g (fun n => (hg n).1) f hf).2 t0
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g₁ (fun n => (hg n).2.1) f₁ hf1).2 t1
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g₂ (fun n => (hg n).2.2.1) f₂ hf2).2 t2
  have hw : w ∈ K := hK.mem_of_tendsto t (Eventually.of_forall hv)
  exact memH_congr ((hmem _).1 hw) hf.coeFn_toLp hf1.coeFn_toLp hf2.coeFn_toLp

/-- The derivative of the smoothing `√(s² + ε²) - ε` of the absolute value, used for `|u|` in the
class of (5.3) [pt:action]. -/
private lemma classHMaps_hasDerivAt_smooth {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun t : ℝ => √(t ^ 2 + ε ^ 2) - ε) (s / √(s ^ 2 + ε ^ 2)) s := by
  have h0 : s ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h := (((hasDerivAt_pow 2 s).add_const (ε ^ 2)).sqrt h0).sub_const ε
  refine h.congr_deriv ?_
  rw [show ((2 : ℕ) : ℝ) * s ^ (2 - 1) = 2 * s by norm_num, mul_div_mul_left _ _ two_ne_zero]

/-- The derivative of the smoothed absolute value is at most one in size, used for `|u|` in the
class of (5.3) [pt:action]. -/
private lemma classHMaps_abs_deriv_le (ε s : ℝ) : |s / √(s ^ 2 + ε ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

/-- The derivative of the smoothed absolute value is within one of the sign, used for `|u|` in the
class of (5.3) [pt:action]. -/
private lemma classHMaps_abs_deriv_sub_sign_le (ε s : ℝ) :
    |s / √(s ^ 2 + ε ^ 2) - Real.sign s| ≤ 1 := by
  have h := abs_le.1 (classHMaps_abs_deriv_le ε s)
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have : s / √(s ^ 2 + ε ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.le (Real.sqrt_nonneg _)
    rw [Real.sign_of_neg hs, abs_le]
    constructor <;> linarith [h.1]
  · simp [hs, Real.sign_zero]
  · have : 0 ≤ s / √(s ^ 2 + ε ^ 2) := div_nonneg hs.le (Real.sqrt_nonneg _)
    rw [Real.sign_of_pos hs, abs_le]
    constructor <;> linarith [h.2]

/-- The smoothing of the absolute value, applied to a real element of the class of (5.3)
[pt:action], stays in the class. -/
private lemma classHMaps_memH_smooth {u u₁ u₂ : ℝ × ℝ → ℝ} (h : MemH u u₁ u₂) {ε : ℝ}
    (hε : 0 < ε) :
    MemH (fun x => √(u x ^ 2 + ε ^ 2) - ε) (fun x => u x / √(u x ^ 2 + ε ^ 2) * u₁ x)
      (fun x => u x / √(u x ^ 2 + ε ^ 2) * u₂ x) := by
  obtain ⟨hu, hu1, hu2, φ, hφ, t0, t1, t2⟩ := h
  set Φ : ℝ → ℝ := fun t => √(t ^ 2 + ε ^ 2) - ε with hΦ
  set D : ℝ → ℝ := fun t => t / √(t ^ 2 + ε ^ 2) with hD
  have hΦd : ∀ s, HasDerivAt Φ (D s) s := classHMaps_hasDerivAt_smooth hε
  have hΦc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ :=
    (((contDiff_id.pow 2).add contDiff_const).sqrt fun t => by
      have : 0 < t ^ 2 + ε ^ 2 := by positivity
      exact this.ne').sub contDiff_const
  have hΦ0 : Φ 0 = 0 := by simp [hΦ, Real.sqrt_sq hε.le]
  have hDc : Continuous D :=
    continuous_id.div (by fun_prop) fun t => by
      have : 0 < t ^ 2 + ε ^ 2 := by positivity
      exact (Real.sqrt_pos.2 this).ne'
  have hD1 : ∀ s, ‖D s‖ ≤ 1 := classHMaps_abs_deriv_le ε
  have hlip : LipschitzWith 1 Φ :=
    lipschitzWith_of_nnNorm_deriv_le (fun s => (hΦd s).differentiableAt) fun s => by
      rw [(hΦd s).deriv, ← NNReal.coe_le_coe]
      exact hD1 s
  have hlip' : ∀ s t, ‖Φ s - Φ t‖ ≤ ‖s - t‖ := fun s t => by
    have := hlip.dist_le_mul s t
    rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at this
  have hle : ∀ (a v : ℝ), ‖D a * v‖ ≤ ‖v‖ := fun a v => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hD1 a)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    t0).exists_seq_tendsto_ae
  have htest : ∀ n, IsTest (fun x => Φ (φ (ns n) x)) := fun n =>
    ⟨hΦc.comp (hφ (ns n)).1, (hφ (ns n)).2.comp_left (g := Φ) hΦ0⟩
  have hpd : ∀ n (e x : ℝ × ℝ),
      pd e (fun y => Φ (φ (ns n) y)) x = D (φ (ns n) x) * pd e (φ (ns n)) x := by
    intro n e x
    have d : HasFDerivAt (φ (ns n)) (fderiv ℝ (φ (ns n)) x) x :=
      (((hφ (ns n)).1.differentiable (by simp)).differentiableAt).hasFDerivAt
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A e) ((hΦd _).comp_hasFDerivAt x d).fderiv
  have hum := hu.aestronglyMeasurable
  have hΦu : MemLp (fun x => Φ (u x)) 2 :=
    hu.of_le (hΦc.continuous.comp_aestronglyMeasurable hum)
      (Eventually.of_forall fun x => by simpa [hΦ0] using hlip' (u x) 0)
  have hDu : ∀ g : ℝ × ℝ → ℝ, MemLp g 2 → MemLp (fun x => D (u x) * g x) 2 := fun g hg =>
    hg.of_le ((hDc.comp_aestronglyMeasurable hum).mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun x => hle _ _)
  have h0 : Tendsto (fun n => eLpNorm ((fun x => Φ (φ (ns n) x)) - fun x => Φ (u x)) 2) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (t0.comp hns.tendsto_atTop) (fun _ => zero_le) fun n => ?_
    exact eLpNorm_mono ((htest n).1.continuous.aestronglyMeasurable.sub
      hΦu.aestronglyMeasurable) fun x => hlip' _ _
  have h1 : ∀ (e : ℝ × ℝ) (g : ℝ × ℝ → ℝ), MemLp g 2 →
      Tendsto (fun n => eLpNorm (pd e (φ n) - g) 2) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (pd e (fun x => Φ (φ (ns n) x)) - fun x => D (u x) * g x) 2)
        atTop (𝓝 0) := by
    intro e g hg t
    have hφm : ∀ n, AEStronglyMeasurable (φ (ns n)) := fun n =>
      (hφ (ns n)).1.continuous.aestronglyMeasurable
    have hpm : ∀ n, AEStronglyMeasurable (pd e (φ (ns n))) := fun n =>
      (((hφ (ns n)).1.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable
    have hFm : ∀ n, AEStronglyMeasurable (fun x => D (φ (ns n) x) * g x) := fun n =>
      (hDc.comp_aestronglyMeasurable (hφm n)).mul hg.aestronglyMeasurable
    have B : Tendsto (fun n => eLpNorm ((fun x => D (φ (ns n) x) * g x) -
        fun x => D (u x) * g x) 2) atTop (𝓝 0) := by
      refine classHMaps_tendsto_of_dominated hFm (hDu g hg).aestronglyMeasurable
        (hg.const_smul (2 : ℝ)) (fun n x => ?_) ?_
      · refine (norm_sub_le _ _).trans ((add_le_add (hle _ _) (hle _ _)).trans_eq ?_)
        rw [Pi.smul_apply, norm_smul, Real.norm_two, two_mul]
      · filter_upwards [hae] with x hx
        exact ((hDc.tendsto _).comp hx).mul_const _
    have A := (t.comp hns.tendsto_atTop).add B
    rw [add_zero] at A
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds A (fun _ => zero_le)
      fun n => ?_
    have e1 : (pd e (fun x => Φ (φ (ns n) x)) - fun x => D (u x) * g x) =
        (fun x => D (φ (ns n) x) * (pd e (φ (ns n)) - g) x) +
          ((fun x => D (φ (ns n) x) * g x) - fun x => D (u x) * g x) := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, hpd]
      ring
    dsimp only
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    exact eLpNorm_mono ((hDc.comp_aestronglyMeasurable (hφm n)).mul
      ((hpm n).sub hg.aestronglyMeasurable)) fun x => hle _ _
  exact ⟨hΦu, hDu u₁ hu1, hDu u₂ hu2, fun n x => Φ (φ (ns n) x), htest, h0,
    h1 _ _ hu1 t1, h1 _ _ hu2 t2⟩

/-! ### Translations and dilations -/

section

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `H¹` is invariant under translations. -/
theorem memH_translate {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) (z : ℝ × ℝ) :
    MemH (fun x => f (x + z)) (fun x => f₁ (x + z)) (fun x => f₂ (x + z)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have := classHMaps_memH_comp h (T := fun x => x + z)
    (MeasurableEquiv.addRight z).measurableEmbedding (c := 1) one_ne_zero ENNReal.one_ne_top
    (by rw [one_smul]; exact map_add_right_eq_self volume z) 1
    (fun φ hφ => ⟨hφ.1.comp (contDiff_id.add contDiff_const),
      hφ.2.comp_homeomorph (Homeomorph.addRight z)⟩)
    (fun φ _ e x => by
      rw [one_smul]
      exact congrArg (fun A : ℝ × ℝ →L[ℝ] 𝕜 => A e) (fderiv_comp_add_right (f := φ) (x := x) z))
  simpa only [one_smul] using this

/-- `H¹` is invariant under dilations, with the gradient of the dilated function. -/
theorem memH_dilate {f f₁ f₂ : ℝ × ℝ → 𝕜} (h : MemH f f₁ f₂) {β : ℝ} (hβ : 0 < β) :
    MemH (fun x => f (β • x)) (fun x => β • f₁ (β • x)) (fun x => β • f₂ (β • x)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine classHMaps_memH_comp h (T := fun x => β • x)
    (Homeomorph.smulOfNeZero β hβ.ne').measurableEmbedding
    (c := ENNReal.ofReal (abs (β ^ Module.finrank ℝ (ℝ × ℝ))⁻¹)) ?_ ENNReal.ofReal_ne_top
    (Measure.map_addHaar_smul volume hβ.ne') β
    (fun φ hφ => ⟨hφ.1.comp (contDiff_id.const_smul β),
      hφ.2.comp_homeomorph (Homeomorph.smulOfNeZero β hβ.ne')⟩)
    (fun φ _ e x => ?_)
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (inv_ne_zero (pow_ne_zero _ hβ.ne'))
  · exact congrArg (fun A : ℝ × ℝ →L[ℝ] 𝕜 => A e) (fderiv_comp_smul (f := φ) (x := x) β)

end

/-! ### Real and imaginary parts, and the absolute value -/

/-- A complex function is in `H¹` exactly when its real and imaginary parts are. -/
theorem memH_complex {f f₁ f₂ : ℝ × ℝ → ℂ} : MemH f f₁ f₂ ↔
    MemH (fun x => (f x).re) (fun x => (f₁ x).re) (fun x => (f₂ x).re) ∧
      MemH (fun x => (f x).im) (fun x => (f₁ x).im) (fun x => (f₂ x).im) := by
  refine ⟨fun h => ⟨classHMaps_memH_clm Complex.reCLM h, classHMaps_memH_clm Complex.imCLM h⟩,
    fun h => ?_⟩
  have key := memH_add_smul (classHMaps_memH_clm Complex.ofRealCLM h.1)
    (classHMaps_memH_clm Complex.ofRealCLM h.2) Complex.I
  have e : ∀ g : ℝ × ℝ → ℂ, ((fun x => Complex.ofRealCLM (g x).re) +
      Complex.I • fun x => Complex.ofRealCLM (g x).im) = g := fun g => by
    funext x
    simp [mul_comm Complex.I, Complex.re_add_im]
  rwa [e f, e f₁, e f₂] at key

/-- The absolute value of a real element of `H¹` is in `H¹`, with gradient `sgn(u) ∇u`. -/
theorem memH_abs {u u₁ u₂ : ℝ × ℝ → ℝ} (h : MemH u u₁ u₂) :
    MemH (fun x => |u x|) (fun x => Real.sign (u x) * u₁ x) (fun x => Real.sign (u x) * u₂ x) := by
  have hu := h.1
  have hu1 := h.2.1
  have hu2 := h.2.2.1
  have hum := hu.aestronglyMeasurable
  let ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hk := fun k => classHMaps_memH_smooth h (hε k)
  have hsq : ∀ s : ℝ, Tendsto (fun k => √(s ^ 2 + ε k ^ 2)) atTop (𝓝 |s|) := fun s => by
    have := ((hε0.pow 2).const_add (s ^ 2)).sqrt
    simpa [Real.sqrt_sq_eq_abs] using this
  have hsign : ∀ s : ℝ, Tendsto (fun k => s / √(s ^ 2 + ε k ^ 2)) atTop (𝓝 (Real.sign s)) := by
    intro s
    by_cases hs : s = 0
    · simp [hs, Real.sign_zero]
    have e : s / |s| = Real.sign s := by
      rcases lt_or_gt_of_ne hs with hn | hp
      · rw [abs_of_neg hn, Real.sign_of_neg hn, div_neg, div_self hs]
      · rw [abs_of_pos hp, Real.sign_of_pos hp, div_self hs]
    rw [← e]
    exact tendsto_const_nhds.div (hsq s) (abs_ne_zero.2 hs)
  have hF : ∀ (g : ℝ × ℝ → ℝ), (∀ k, MemLp (fun x => u x / √(u x ^ 2 + ε k ^ 2) * g x) 2) →
      MemLp g 2 → MemLp (fun x => Real.sign (u x) * g x) 2 ∧
        Tendsto (fun k => eLpNorm ((fun x => u x / √(u x ^ 2 + ε k ^ 2) * g x) -
          fun x => Real.sign (u x) * g x) 2) atTop (𝓝 0) := by
    intro g hgk hg
    have hlim : ∀ᵐ x, Tendsto (fun k => u x / √(u x ^ 2 + ε k ^ 2) * g x) atTop
        (𝓝 (Real.sign (u x) * g x)) :=
      Eventually.of_forall fun x => (hsign (u x)).mul_const _
    have hm : AEStronglyMeasurable (fun x => Real.sign (u x) * g x) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hgk k).aestronglyMeasurable) hlim
    refine ⟨hg.of_le hm (Eventually.of_forall fun x => ?_),
      classHMaps_tendsto_of_dominated (fun k => (hgk k).aestronglyMeasurable) hm hg
        (fun k x => ?_) hlim⟩
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rcases Real.sign_apply_eq (u x) with e | e | e <;> simp [e]
    · rw [← sub_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (classHMaps_abs_deriv_sub_sign_le _ _)
  have habs : MemLp (fun x => |u x|) 2 :=
    hu.of_le (continuous_abs.comp_aestronglyMeasurable hum)
      (Eventually.of_forall fun x => by simp)
  have h0 : Tendsto (fun k => eLpNorm ((fun x => √(u x ^ 2 + ε k ^ 2) - ε k) - fun x => |u x|) 2)
      atTop (𝓝 0) := by
    refine classHMaps_tendsto_of_dominated (fun k => (hk k).1.aestronglyMeasurable)
      habs.aestronglyMeasurable hu (fun k x => ?_) (Eventually.of_forall fun x => ?_)
    · have h1 : |u x| ≤ √(u x ^ 2 + ε k ^ 2) :=
        Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have h2 : √(u x ^ 2 + ε k ^ 2) ≤ |u x| + ε k := by
        refine Real.sqrt_le_iff.2 ⟨add_nonneg (abs_nonneg _) (hε k).le, ?_⟩
        nlinarith [sq_abs (u x), mul_nonneg (abs_nonneg (u x)) (hε k).le]
      have h3 : ε k ≤ √(u x ^ 2 + ε k ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [abs_nonneg (u x)]
    · simpa using (hsq (u x)).sub hε0
  have g1 := hF u₁ (fun k => (hk k).2.1) hu1
  have g2 := hF u₂ (fun k => (hk k).2.2.1) hu2
  exact classHMaps_memH_of_tendsto habs g1.1 g2.1 hk h0 g1.2 g2.2

end AndersonEdge
