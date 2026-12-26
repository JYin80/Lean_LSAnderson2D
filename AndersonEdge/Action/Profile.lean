module

public import AndersonEdge.Action.Zero
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Distance to the minimizers

The distance to the set of all minimizers of (5.3) [pt:action] at a limit point `(h₀, τ₀)`, for one
definition at positive mesh and at mesh zero, and Lemma 14 [pt:compact] as a statement with
thresholds. No uniqueness of the minimizer is used.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

open Classical in
/-- `g` is within `ε` of a minimizer of (5.3) [pt:action] at `(h₀, τ₀)`, as in
(5.8) [pt:shape]. For `h₀ > 0` the distance is the one of `ℓ²`. For `h₀ = 0` it is the one of
`L²(ℝ²)` between the step function of `g` on the mesh `h` and the dilated optimizers. The sets of
minimizers contain all translates and phases. -/
def NearSet (h₀ τ₀ h ε : ℝ) (g : Plane → ℂ) : Prop :=
  if h₀ = 0 then ∃ w w₁ w₂ : ℝ × ℝ → ℂ, IsOptimizer w w₁ w₂ ∧
    ∫⁻ x, ‖stepFun h g x - Real.sqrt τ₀ • w (Real.sqrt τ₀ • x)‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2)
  else ∃ f, IsUnitVec f ∧ meshAction h₀ τ₀ f = meshRate h₀ τ₀ ∧
    ∑' x, ‖g x - f x‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2)

section

open Filter Topology
open scoped ENNReal InnerProductSpace

/-- The space `L²(ℝ²)` in which the distances of (5.8) [pt:shape] are measured. -/
local notation "E₂" => Lp ℂ 2 (volume : Measure (ℝ × ℝ))

/-- Lebesgue measure on the plane is a Haar measure. -/
private lemma actProf_haar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] actProf_haar

/-- Translations preserve Lebesgue measure on the plane. -/
private lemma actProf_mp (a : ℝ × ℝ) :
    MeasurePreserving (fun x : ℝ × ℝ => x + a) volume volume :=
  measurePreserving_add_right volume a

/-- Translation by `a` on `L²(ℝ²)`. -/
local notation:max "shiftL " a:max => Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ
  (fun x : ℝ × ℝ => x + a) (actProf_mp a)

/-! ### Sums over the lattice and integrals of step functions -/

/-- Square summability on the lattice. -/
private lemma actProf_memℓp {f : Plane → ℂ} : Memℓp f 2 ↔ Summable fun x => ‖f x‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp

/-- The cell index on a line is measurable. -/
private lemma actProf_measurable_floor (h : ℝ) : Measurable fun t : ℝ => ⌊t / h⌋ := by
  refine measurable_to_countable' fun k => ?_
  have e : (fun t : ℝ => ⌊t / h⌋) ⁻¹' {k} = (fun t => t / h) ⁻¹' Set.Ico (k : ℝ) (k + 1) := by
    ext t
    simp [Int.floor_eq_iff]
  rw [e]
  exact measurableSet_Ico.preimage (measurable_id.div_const h)

/-- The two forms of the `ℓ²` norm of a square summable function. -/
private lemma actProf_tsum_enorm {f : Plane → ℂ} (hf : Memℓp f 2) :
    ∑' x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∑' x, ‖f x‖ ^ 2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (actProf_memℓp.1 hf)]
  exact tsum_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The squared `L²` norm of a step function is the squared `ℓ²` norm of the lattice function. -/
private lemma actProf_lintegral_stepFun {h : ℝ} (hh : h ≠ 0) (g : Plane → ℂ) :
    ∫⁻ x, ‖stepFun h g x‖ₑ ^ 2 = ∑' n, ‖g n‖ₑ ^ 2 := by
  have mf : Measurable fun t : ℝ => ⌊t / h⌋ := actProf_measurable_floor h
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

/-- The step function is measurable jointly in the lattice function and the point. -/
private lemma actProf_measurable_stepFun (h : ℝ) :
    Measurable fun p : (Plane → ℂ) × (ℝ × ℝ) => stepFun h p.1 p.2 := by
  have mf : Measurable fun t : ℝ => ⌊t / h⌋ := actProf_measurable_floor h
  have mc : Measurable fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane) :=
    (mf.comp measurable_fst).prodMk (mf.comp measurable_snd)
  have ev : Measurable fun q : (Plane → ℂ) × Plane => q.1 q.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact (ev.comp (measurable_fst.prodMk (mc.comp measurable_snd))).div_const _

/-- A step function is measurable. -/
private lemma actProf_aesm (h : ℝ) (g : Plane → ℂ) :
    AEStronglyMeasurable (stepFun h g) volume :=
  ((actProf_measurable_stepFun h).comp
    (measurable_const.prodMk measurable_id (f := fun _ => g))).aestronglyMeasurable

/-! ### The space `L²(ℝ²)` -/

/-- The squared norm of an element of `L²` as an integral of a representative. -/
private lemma actProf_norm_sq {D : E₂} {d : ℝ × ℝ → ℂ} (hd : ⇑D =ᵐ[volume] d) :
    ‖D‖ ^ 2 = ∫ x, ‖d x‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, L2.inner_def, ← integral_re (L2.integrable_inner D D)]
  refine integral_congr_ae (hd.mono fun x hx => ?_)
  simp only [hx]
  exact inner_self_eq_norm_sq _

/-- The lower integral of the square of an `L²` function. -/
private lemma actProf_lintegral_sq {F : ℝ × ℝ → ℂ} (hF : MemLp F 2) :
    ∫⁻ x, ‖F x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖F x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hF.integrable_norm_pow two_ne_zero)
    (Eventually.of_forall fun _ => by positivity)]
  exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The integral of the squared distance to an element of `L²`. -/
private lemma actProf_lintegral_dist {F : ℝ × ℝ → ℂ} (hF : MemLp F 2 volume) (P : E₂) :
    ∫⁻ x, ‖F x - P x‖ₑ ^ 2 = ENNReal.ofReal (‖hF.toLp F - P‖ ^ 2) := by
  have h1 : ⇑(hF.toLp F - P) =ᵐ[volume] fun x => F x - P x := by
    filter_upwards [Lp.coeFn_sub (hF.toLp F) P, hF.coeFn_toLp] with x h2 h3
    rw [h2, Pi.sub_apply, h3]
  rw [actProf_norm_sq h1]
  exact actProf_lintegral_sq (hF.sub (Lp.memLp P))

/-- A step function at finite distance from an element of `L²` is in `L²`. -/
private lemma actProf_memLp_of_dist {h c : ℝ} {g : Plane → ℂ} {P : E₂}
    (hd : ∫⁻ x, ‖stepFun h g x - P x‖ₑ ^ 2 ≤ ENNReal.ofReal c) : MemLp (stepFun h g) 2 := by
  have m : AEStronglyMeasurable (fun x => stepFun h g x - P x) volume :=
    (actProf_aesm h g).sub (Lp.aestronglyMeasurable P)
  have h1 : MemLp (fun x => stepFun h g x - P x) 2 := by
    rw [memLp_iff,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top m]
    simpa using hd.trans_lt ENNReal.ofReal_lt_top
  exact (h1.add (Lp.memLp P)).ae_eq (Eventually.of_forall fun x => sub_add_cancel _ _)

/-- A step function is in `L²` exactly if the lattice function is in `ℓ²`. -/
private lemma actProf_memLp_iff {h : ℝ} (hh : h ≠ 0) (g : Plane → ℂ) :
    MemLp (stepFun h g) 2 ↔ ∑' n, ‖g n‖ₑ ^ 2 < ∞ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (actProf_aesm h g), ← actProf_lintegral_stepFun hh]
  simp

/-- Dilation by `√τ` with the factor `√τ` preserves the `L²` norm on the plane. -/
private lemma actProf_dilate {τ : ℝ} (hτ : 0 < τ) (F : ℝ × ℝ → ℂ) :
    ∫ x, ‖√τ • F (√τ • x)‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  have h1 : ∀ x : ℝ × ℝ, ‖√τ • F (√τ • x)‖ ^ 2 = τ * (fun y => ‖F y‖ ^ 2) (√τ • x) := fun x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hτ.le]
  simp only [h1]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun y => ‖F y‖ ^ 2)]
  simp [Real.sq_sqrt hτ.le, abs_of_pos hτ, hτ.ne']

/-- The squared norm on a set, compared with that of a nearby function. -/
private lemma actProf_young {F G : ℝ × ℝ → ℂ} (hF : MemLp F 2) (hG : MemLp G 2)
    (B : Set (ℝ × ℝ)) :
    ∫ x in B, ‖F x‖ ^ 2 ≤ 8 / 7 * (∫ x in B, ‖G x‖ ^ 2) + 8 * ∫ x, ‖F x - G x‖ ^ 2 := by
  have iF := hF.integrable_norm_pow two_ne_zero
  have iG := hG.integrable_norm_pow two_ne_zero
  have iD : Integrable fun x => ‖F x - G x‖ ^ 2 := (hF.sub hG).integrable_norm_pow two_ne_zero
  have h1 : ∀ x, ‖F x‖ ^ 2 ≤ 8 / 7 * ‖G x‖ ^ 2 + 8 * ‖F x - G x‖ ^ 2 := fun x => by
    have h2 : ‖F x‖ ≤ ‖G x‖ + ‖F x - G x‖ := by
      have := norm_add_le (G x) (F x - G x)
      rwa [add_sub_cancel] at this
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖G x‖ - 7 * ‖F x - G x‖)]
  calc ∫ x in B, ‖F x‖ ^ 2
      ≤ ∫ x in B, (8 / 7 * ‖G x‖ ^ 2 + 8 * ‖F x - G x‖ ^ 2) :=
        integral_mono iF.restrict
          ((iG.const_mul _).add (iD.const_mul _)).restrict h1
    _ = 8 / 7 * (∫ x in B, ‖G x‖ ^ 2) + 8 * ∫ x in B, ‖F x - G x‖ ^ 2 := by
        rw [integral_add (iG.const_mul _).restrict (iD.const_mul _).restrict,
          integral_const_mul, integral_const_mul]
    _ ≤ 8 / 7 * (∫ x in B, ‖G x‖ ^ 2) + 8 * ∫ x, ‖F x - G x‖ ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral iD (Eventually.of_forall fun _ => by positivity)) (by norm_num))

/-- A representative of a translate. -/
private lemma actProf_shift_ae (a : ℝ × ℝ) {F : E₂} {f : ℝ × ℝ → ℂ} (h : ⇑F =ᵐ[volume] f) :
    ⇑(shiftL a F) =ᵐ[volume] fun x => f (x + a) :=
  (Lp.coeFn_compMeasurePreserving F (actProf_mp a)).trans
    ((actProf_mp a).quasiMeasurePreserving.ae_eq_comp h)

/-- Translations are continuous on `L²`. -/
private lemma actProf_shift_continuous (F : E₂) : Continuous fun a : ℝ × ℝ => shiftL a F := by
  have hc : Continuous fun a : ℝ × ℝ =>
      (⟨fun x => x + a, continuous_id.add continuous_const⟩ : C(ℝ × ℝ, ℝ × ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hc
    (fun a => actProf_mp a) ENNReal.ofNat_ne_top

/-- Translating back and forth. -/
private lemma actProf_shift_neg (a : ℝ × ℝ) (F : E₂) : shiftL (-a) (shiftL a F) = F := by
  refine Lp.ext ((actProf_shift_ae (-a) (actProf_shift_ae a (EventuallyEq.refl _ _))).trans
    (Eventually.of_forall fun x => ?_))
  simp

/-- Compactly supported functions are dense in `L²`. -/
private lemma actProf_approx (p : E₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : ℝ × ℝ → ℂ) (F : E₂), HasCompactSupport f ∧ ⇑F =ᵐ[volume] f ∧ ‖p - F‖ ≤ δ := by
  obtain ⟨f, hc, hn, -, hf⟩ := MemLp.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (Lp.memLp p) (ε := ENNReal.ofReal δ) (by simpa using hδ)
  refine ⟨f, hf.toLp f, hc, hf.coeFn_toLp, ?_⟩
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hδ.le (le_of_eq_of_le (eLpNorm_congr_ae ?_) hn)
  filter_upwards [Lp.coeFn_sub p (hf.toLp f), hf.coeFn_toLp] with x h1 h2
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply]

/-- Translates to infinity tend weakly to zero. -/
private lemma actProf_weak (p Q : E₂) {a : ℕ → ℝ × ℝ}
    (ha : Tendsto (fun n => ‖a n‖) atTop atTop) :
    Tendsto (fun n => ⟪p, shiftL (a n) Q⟫_ℂ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set δ := min 1 (η / (‖Q‖ + ‖p‖ + 2)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨f, F, hf, hF, hpF⟩ := actProf_approx p hδ0
  obtain ⟨g, G, hg, hG, hQG⟩ := actProf_approx Q hδ0
  obtain ⟨R, hR⟩ := (hf.isCompact.union hg.isCompact).isBounded.subset_closedBall 0
  filter_upwards [ha.eventually_gt_atTop (2 * R)] with n hn
  have h0 : ⟪F, shiftL (a n) G⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hF, actProf_shift_ae (a n) hG] with x h1 h2
    rw [h1, h2]
    by_cases hx : f x = 0
    · simp [hx]
    have h3 : x ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR (Or.inl (subset_tsupport _ hx))
    have h4 : g (x + a n) = 0 := by
      by_contra h5
      have h6 : x + a n ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR (Or.inr (subset_tsupport _ h5))
      rw [mem_closedBall_zero_iff] at h3 h6
      have h7 := norm_sub_le (x + a n) x
      rw [add_sub_cancel_left] at h7
      linarith
    simp [h4]
  have h1 : ⟪p, shiftL (a n) Q⟫_ℂ =
      ⟪p - F, shiftL (a n) Q⟫_ℂ + ⟪F, shiftL (a n) (Q - G)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right, h0]
    ring
  have h2 : ‖F‖ ≤ ‖p‖ + δ := (norm_le_norm_add_norm_sub p F).trans (by gcongr)
  have h3 : δ ≤ 1 := min_le_left _ _
  have h4 : δ * (‖Q‖ + ‖p‖ + 2) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  rw [dist_zero_right, h1]
  calc ‖⟪p - F, shiftL (a n) Q⟫_ℂ + ⟪F, shiftL (a n) (Q - G)⟫_ℂ‖
      ≤ ‖p - F‖ * ‖shiftL (a n) Q‖ + ‖F‖ * ‖shiftL (a n) (Q - G)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ δ * ‖Q‖ + (‖p‖ + δ) * δ := by
        rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
        gcongr
    _ < η := by nlinarith [norm_nonneg p, norm_nonneg Q]

/-! ### Sets of unit functions that are compact modulo translations -/

/-- The closed neighbourhood of such a set, symmetric under the sign, is closed. -/
private lemma actProf_closed {M : Set E₂} (hn : ∀ P ∈ M, ‖P‖ = 1)
    (hcpt : ∀ P : ℕ → E₂, (∀ n, P n ∈ M) → ∃ (k : ℕ → ℕ) (a : ℕ → ℝ × ℝ) (Q : E₂),
      StrictMono k ∧ Tendsto (fun n => shiftL (a n) (P (k n))) atTop (𝓝 Q) ∧
        ∀ (φ : ℕ → ℕ) (z : ℝ × ℝ), StrictMono φ → Tendsto (a ∘ φ) atTop (𝓝 z) →
          shiftL (-z) Q ∈ M)
    (hneg : ∀ P ∈ M, -P ∈ M) (ε : ℝ) :
    IsClosed {p : E₂ | ∃ P ∈ M, ‖p - P‖ ≤ ε} := by
  refine IsSeqClosed.isClosed fun p q hp hq => ?_
  choose P hP hd using hp
  obtain ⟨k, a, Q, hk, hQ, hmem⟩ := hcpt P hP
  have hQ1 : ‖Q‖ = 1 := tendsto_nhds_unique hQ.norm
    (by simp only [LinearIsometry.norm_map, hn _ (hP _)]; exact tendsto_const_nhds)
  have hle : ∀ n, ‖q - shiftL (-a n) Q‖ ≤
      ‖p (k n) - q‖ + ε + ‖shiftL (a n) (P (k n)) - Q‖ := fun n => by
    have h1 : ‖P (k n) - shiftL (-a n) Q‖ = ‖shiftL (a n) (P (k n)) - Q‖ := by
      conv_lhs => arg 1; arg 1; rw [← actProf_shift_neg (a n) (P (k n))]
      rw [← map_sub, LinearIsometry.norm_map]
    have h2 := norm_sub_le_norm_sub_add_norm_sub q (p (k n)) (shiftL (-a n) Q)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (p (k n)) (P (k n)) (shiftL (-a n) Q)
    rw [norm_sub_rev q (p (k n))] at h2
    linarith [hd (k n)]
  have hup : Tendsto (fun n => ‖p (k n) - q‖ + ε + ‖shiftL (a n) (P (k n)) - Q‖) atTop (𝓝 ε) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (hq.comp hk.tendsto_atTop)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1 hQ
    simpa using (h1.add_const ε).add h2
  by_cases hb : Tendsto (fun n => ‖a n‖) atTop atTop
  · -- the translations escape to infinity
    have h1 : Tendsto (fun n => ‖q - shiftL (-a n) Q‖ ^ 2) atTop (𝓝 (‖q‖ ^ 2 + 1)) := by
      have h2 := actProf_weak q Q (a := fun n => -a n) (by simpa only [norm_neg] using hb)
      have h3 := ((Complex.continuous_re.tendsto 0).comp h2).const_mul 2
      have h4 := (h3.const_sub (‖q‖ ^ 2)).add_const 1
      rw [Complex.zero_re, mul_zero, sub_zero] at h4
      refine h4.congr fun n => ?_
      rw [norm_sub_sq (𝕜 := ℂ), LinearIsometry.norm_map, hQ1, one_pow]
      rfl
    have h5 : ‖q‖ ^ 2 + 1 ≤ ε ^ 2 := le_of_tendsto_of_tendsto' h1 (hup.pow 2) fun n =>
      pow_le_pow_left₀ (norm_nonneg _) (hle n) 2
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hd 0)
    have h6 := parallelogram_law_with_norm ℂ q (P 0)
    rw [hn _ (hP 0)] at h6
    by_cases h7 : ‖q - P 0‖ ^ 2 ≤ ‖q‖ ^ 2 + 1
    · exact ⟨P 0, hP 0, (pow_le_pow_iff_left₀ (norm_nonneg _) hε two_ne_zero).1 (h7.trans h5)⟩
    · refine ⟨-P 0, hneg _ (hP 0), (pow_le_pow_iff_left₀ (norm_nonneg _) hε two_ne_zero).1 ?_⟩
      rw [sub_neg_eq_add]
      nlinarith
  · -- a subsequence of the translations converges
    obtain ⟨R, hR⟩ : ∃ R, ∃ᶠ n in atTop, ‖a n‖ ≤ R := by
      rw [tendsto_atTop] at hb
      obtain ⟨R, hR⟩ := not_forall.1 hb
      exact ⟨R, (not_eventually.1 hR).mono fun n h => (not_le.1 h).le⟩
    obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).tendsto_subseq'
      (hR.mono fun n h => mem_closedBall_zero_iff.2 h)
    refine ⟨_, hmem φ z hφ hz, ?_⟩
    have h1 : Tendsto (fun n => ‖q - shiftL (-a (φ n)) Q‖) atTop (𝓝 ‖q - shiftL (-z) Q‖) :=
      (tendsto_const_nhds.sub (((actProf_shift_continuous Q).tendsto (-z)).comp hz.neg)).norm
    exact le_of_tendsto_of_tendsto' h1 (hup.comp hφ.tendsto_atTop) fun n => hle (φ n)

/-- Uniform tightness: each element of such a set has mass `3/4` in a square of one fixed side,
end of §5.5 [ext:4.5]. -/
private lemma actProf_tight {M : Set E₂} (hn : ∀ P ∈ M, ‖P‖ = 1)
    (hcpt : ∀ P : ℕ → E₂, (∀ n, P n ∈ M) → ∃ (k : ℕ → ℕ) (a : ℕ → ℝ × ℝ) (Q : E₂),
      StrictMono k ∧ Tendsto (fun n => shiftL (a n) (P (k n))) atTop (𝓝 Q) ∧
        ∀ (φ : ℕ → ℕ) (z : ℝ × ℝ), StrictMono φ → Tendsto (a ∘ φ) atTop (𝓝 z) →
          shiftL (-z) Q ∈ M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ P ∈ M, ∃ c : ℝ × ℝ,
      (3 : ℝ) / 4 ≤ ∫ x in Metric.closedBall c R, ‖P x‖ ^ 2 := by
  by_contra H
  have H' : ∀ R : ℝ, 0 ≤ R → ∃ P ∈ M, ∀ c : ℝ × ℝ,
      ∫ x in Metric.closedBall c R, ‖P x‖ ^ 2 < 3 / 4 := fun R hR => by
    by_contra h
    refine H ⟨R, hR, fun P hP => ?_⟩
    by_contra h'
    exact h ⟨P, hP, fun c => not_le.1 fun hc => h' ⟨c, hc⟩⟩
  choose P hP hlt using fun n : ℕ => H' n (Nat.cast_nonneg n)
  obtain ⟨k, a, Q, hk, hQ, -⟩ := hcpt P hP
  have hQ1 : ‖Q‖ = 1 := tendsto_nhds_unique hQ.norm
    (by simp only [LinearIsometry.norm_map, hn _ (hP _)]; exact tendsto_const_nhds)
  have hQi : Integrable fun x => ‖Q x‖ ^ 2 := (Lp.memLp Q).integrable_norm_pow two_ne_zero
  have hball : Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : ℝ × ℝ) n, ‖Q x‖ ^ 2) atTop
      (𝓝 1) := by
    have h1 := tendsto_setIntegral_of_monotone (μ := volume) (f := fun x => ‖Q x‖ ^ 2)
      (s := fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ) n) (fun _ => measurableSet_closedBall)
      (fun m n h => Metric.closedBall_subset_closedBall (Nat.cast_le.2 h)) hQi.integrableOn
    rwa [Metric.iUnion_closedBall_nat, setIntegral_univ,
      ← actProf_norm_sq (EventuallyEq.refl _ _), hQ1, one_pow] at h1
  obtain ⟨ρ, hρ⟩ := (hball.eventually (lt_mem_nhds (by norm_num : (7 : ℝ) / 8 < 1))).exists
  have h0 : Tendsto (fun n => ‖Q - shiftL (a n) (P (k n))‖ ^ 2) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := Q)).sub hQ).norm.pow 2)
  obtain ⟨n, h1, h2⟩ := ((h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))).and
    (hk.tendsto_atTop.eventually_ge_atTop ρ)).exists
  have h3 := actProf_young (Lp.memLp Q) (Lp.memLp (shiftL (a n) (P (k n))))
    (Metric.closedBall (0 : ℝ × ℝ) ρ)
  have h4 : ∫ x, ‖Q x - shiftL (a n) (P (k n)) x‖ ^ 2 = ‖Q - shiftL (a n) (P (k n))‖ ^ 2 :=
    (actProf_norm_sq (Lp.coeFn_sub _ _)).symm
  have h5 : ∫ x in Metric.closedBall (0 : ℝ × ℝ) ρ, ‖shiftL (a n) (P (k n)) x‖ ^ 2 =
      ∫ x in Metric.closedBall (a n) ρ, ‖P (k n) x‖ ^ 2 := by
    rw [← (actProf_mp (a n)).setIntegral_preimage_emb
      (measurableEmbedding_addRight (a n)) (fun y => ‖P (k n) y‖ ^ 2),
      show (fun x => x + a n) ⁻¹' Metric.closedBall (a n) ρ = Metric.closedBall 0 ρ by
        ext y
        simp [dist_eq_norm]]
    refine setIntegral_congr_ae measurableSet_closedBall
      ((actProf_shift_ae (a n) (EventuallyEq.refl _ (P (k n)))).mono fun x hx _ => ?_)
    rw [hx]
  have h6 : ∫ x in Metric.closedBall (a n) ρ, ‖P (k n) x‖ ^ 2 ≤
      ∫ x in Metric.closedBall (a n) (k n), ‖P (k n) x‖ ^ 2 :=
    setIntegral_mono_set ((Lp.memLp (P (k n))).integrable_norm_pow two_ne_zero).integrableOn
      (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun _ hx =>
        Metric.closedBall_subset_closedBall (Nat.cast_le.2 h2) hx)
  have h7 := hlt (k n) (a n)
  linarith

/-! ### The two sets of minimizers -/

/-- A phase times an optimizer of (5.3) [pt:action] at mesh zero is an optimizer. -/
private lemma actProf_opt_smul {w w₁ w₂ : ℝ × ℝ → ℂ} (hw : IsOptimizer w w₁ w₂) {c : ℂ}
    (hc : ‖c‖ = 1) : IsOptimizer (c • w) (c • w₁) (c • w₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := memH_add_smul hw.1 hw.1 (c - 1)
    have e : ∀ u : ℝ × ℝ → ℂ, u + (c - 1) • u = c • u := fun u => by
      rw [sub_smul, one_smul]
      abel
    rwa [e, e, e] at h
  · simpa [cMass, hc] using hw.2.1
  · simpa [cKin, hc] using hw.2.2.1
  · simpa [cQuart, hc] using hw.2.2.2

/-- A translate of an optimizer is an optimizer. -/
private lemma actProf_opt_shift {w w₁ w₂ : ℝ × ℝ → ℂ} (hw : IsOptimizer w w₁ w₂) (z : ℝ × ℝ) :
    IsOptimizer (fun x => w (x + z)) (fun x => w₁ (x + z)) (fun x => w₂ (x + z)) :=
  ⟨memH_translate hw.1 z,
    (integral_add_right_eq_self (fun x => ‖w x‖ ^ 2) z).trans hw.2.1,
    (integral_add_right_eq_self (fun x => ‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) z).trans hw.2.2.1,
    (integral_add_right_eq_self (fun x => ‖w x‖ ^ 4) z).trans hw.2.2.2⟩

/-- A phase times a lattice minimizer is a minimizer. -/
private lemma actProf_min_smul {h τ : ℝ} {f : Plane → ℂ} (hf : IsUnitVec f)
    (hm : meshAction h τ f = meshRate h τ) {c : ℂ} (hc : ‖c‖ = 1) :
    IsUnitVec (c • f) ∧ meshAction h τ (c • f) = meshRate h τ := by
  have e : ∀ z : ℂ, ‖c * z‖ = ‖z‖ := fun z => by rw [norm_mul, hc, one_mul]
  refine ⟨⟨hf.1.const_smul c, ?_⟩, ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul, e] using hf.2
  · rw [← hm]
    simp only [meshAction, kinetic, meshQuart, Pi.smul_apply, smul_eq_mul, ← mul_sub, e]

/-- A translate of a lattice minimizer is a minimizer. -/
private lemma actProf_min_shift {h τ : ℝ} {f : Plane → ℂ} (hf : IsUnitVec f)
    (hm : meshAction h τ f = meshRate h τ) (z : Plane) :
    IsUnitVec (fun x => f (x + z)) ∧ meshAction h τ (fun x => f (x + z)) = meshRate h τ := by
  have t : ∀ F : Plane → ℝ, ∑' x, F (x + z) = ∑' x, F x := fun F => (Equiv.addRight z).tsum_eq F
  refine ⟨⟨actProf_memℓp.2 ?_, (t fun x => ‖f x‖ ^ 2).trans hf.2⟩, ?_⟩
  · exact (Equiv.addRight z).summable_iff.2 (actProf_memℓp.1 hf.1)
  · have k : kinetic h (fun x => f (x + z)) = kinetic h f := by
      rw [kinetic, kinetic, ← t fun x => ‖f (x + (1, 0)) - f x‖ ^ 2 + ‖f (x + (0, 1)) - f x‖ ^ 2]
      simp only [add_right_comm]
    have q : meshQuart h (fun x => f (x + z)) = meshQuart h f := by
      rw [meshQuart, meshQuart, t fun x => ‖f x‖ ^ 4]
    rw [← hm, meshAction, meshAction, k, q]

/-- At mesh zero the dilated optimizers are unit functions, symmetric under the sign and compact
modulo translations, and `NearSet` is the distance to them. -/
private lemma actProf_data_zero {τ : ℝ} (hτ : 0 < τ) : ∃ M : Set E₂,
    (∀ P ∈ M, ‖P‖ = 1) ∧ (∀ P ∈ M, -P ∈ M) ∧
    (∀ P : ℕ → E₂, (∀ n, P n ∈ M) → ∃ (k : ℕ → ℕ) (a : ℕ → ℝ × ℝ) (Q : E₂),
      StrictMono k ∧ Tendsto (fun n => shiftL (a n) (P (k n))) atTop (𝓝 Q) ∧
        ∀ (φ : ℕ → ℕ) (z : ℝ × ℝ), StrictMono φ → Tendsto (a ∘ φ) atTop (𝓝 z) →
          shiftL (-z) Q ∈ M) ∧
    ∀ (h ε : ℝ) (g : Plane → ℂ), NearSet 0 τ h ε g ↔
      ∃ P ∈ M, ∫⁻ x, ‖stepFun h g x - P x‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2) := by
  have hG : ∀ u u₁ u₂ : ℝ × ℝ → ℂ, IsOptimizer u u₁ u₂ → MemLp (fun x => √τ • u (√τ • x)) 2 :=
    fun u u₁ u₂ hu => (memH_dilate hu.1 (Real.sqrt_pos.2 hτ)).1.const_smul (√τ)
  refine ⟨{P | ∃ w w₁ w₂ : ℝ × ℝ → ℂ, IsOptimizer w w₁ w₂ ∧
    ⇑P =ᵐ[volume] fun x => √τ • w (√τ • x)}, ?_, ?_, ?_, ?_⟩
  · rintro P ⟨w, w₁, w₂, hw, hP⟩
    have h1 : ‖P‖ ^ 2 = 1 := by
      rw [actProf_norm_sq hP, actProf_dilate hτ]
      exact hw.2.1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  · rintro P ⟨w, w₁, w₂, hw, hP⟩
    refine ⟨_, _, _, actProf_opt_smul hw (c := -1) (by simp), ?_⟩
    filter_upwards [Lp.coeFn_neg P, hP] with x h1 h2
    rw [h1, Pi.neg_apply, h2]
    simp
  · intro P hP
    choose w w₁ w₂ hw hPw using hP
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
    have hr := Real.sqrt_pos.2 hτ
    have hQ := (hG _ _ _ hg).coeFn_toLp
    refine ⟨k, fun n => (√τ)⁻¹ • z n, (hG _ _ _ hg).toLp _, hk, ?_, ?_⟩
    · have e : ∀ n, ‖shiftL ((√τ)⁻¹ • z n) (P (k n)) - (hG _ _ _ hg).toLp _‖ ^ 2 =
          cMass fun x => w (k n) (x + z n) - g x := fun n => by
        have h1 : ⇑(shiftL ((√τ)⁻¹ • z n) (P (k n)) - (hG _ _ _ hg).toLp _) =ᵐ[volume]
            fun x => √τ • (fun y => w (k n) (y + z n) - g y) (√τ • x) := by
          filter_upwards [Lp.coeFn_sub (shiftL ((√τ)⁻¹ • z n) (P (k n))) ((hG _ _ _ hg).toLp _),
            actProf_shift_ae ((√τ)⁻¹ • z n) (hPw (k n)), hQ] with x h2 h3 h4
          rw [h2, Pi.sub_apply, h3, h4, smul_add, smul_inv_smul₀ hr.ne', smul_sub]
        rw [actProf_norm_sq h1, actProf_dilate hτ (fun y => w (k n) (y + z n) - g y), cMass]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 := (hl.congr fun n => (e n).symm).sqrt
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h2
    · intro φ z' _ _
      refine ⟨_, _, _, actProf_opt_shift hg (-(√τ • z')), ?_⟩
      filter_upwards [actProf_shift_ae (-z') hQ] with x hx
      rw [hx]
      simp only [smul_add, smul_neg]
  · intro h ε g
    rw [NearSet, ite_eq_left rfl]
    constructor
    · rintro ⟨w, w₁, w₂, hw, hd⟩
      have h1 := (hG w w₁ w₂ hw).coeFn_toLp
      refine ⟨_, ⟨w, w₁, w₂, hw, h1⟩, (lintegral_congr_ae (h1.mono fun x hx => ?_)).trans_le hd⟩
      simp only [hx]
    · rintro ⟨P, ⟨w, w₁, w₂, hw, hP⟩, hd⟩
      refine ⟨w, w₁, w₂, hw, le_of_eq_of_le (lintegral_congr_ae (hP.mono fun x hx => ?_)) hd⟩
      simp only [hx]

/-- At a positive mesh the step functions on the unit mesh of the lattice minimizers are unit
functions, symmetric under the sign and compact modulo translations, and `NearSet` is the distance
to them. -/
private lemma actProf_data_pos {h₀ τ₀ : ℝ} (hh₀ : 0 < h₀) (hτ₀ : 0 < τ₀) : ∃ M : Set E₂,
    (∀ P ∈ M, ‖P‖ = 1) ∧ (∀ P ∈ M, -P ∈ M) ∧
    (∀ P : ℕ → E₂, (∀ n, P n ∈ M) → ∃ (k : ℕ → ℕ) (a : ℕ → ℝ × ℝ) (Q : E₂),
      StrictMono k ∧ Tendsto (fun n => shiftL (a n) (P (k n))) atTop (𝓝 Q) ∧
        ∀ (φ : ℕ → ℕ) (z : ℝ × ℝ), StrictMono φ → Tendsto (a ∘ φ) atTop (𝓝 z) →
          shiftL (-z) Q ∈ M) ∧
    ∀ (h ε : ℝ) (g : Plane → ℂ), NearSet h₀ τ₀ h ε g ↔
      ∃ P ∈ M, ∫⁻ x, ‖stepFun 1 g x - P x‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2) := by
  have hG : ∀ u : Plane → ℂ, IsUnitVec u → MemLp (stepFun 1 u) 2 := fun u hu =>
    (step_integrals one_pos hu.1).1
  refine ⟨{P | ∃ f, IsUnitVec f ∧ meshAction h₀ τ₀ f = meshRate h₀ τ₀ ∧
    ⇑P =ᵐ[volume] stepFun 1 f}, ?_, ?_, ?_, ?_⟩
  · rintro P ⟨f, hf, -, hP⟩
    have h1 : ‖P‖ ^ 2 = 1 := by
      rw [actProf_norm_sq hP]
      exact (step_integrals one_pos hf.1).2.2.1.trans hf.2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  · rintro P ⟨f, hf, hm, hP⟩
    obtain ⟨h1, h2⟩ := actProf_min_smul hf hm (c := -1) (by simp)
    refine ⟨_, h1, h2, ?_⟩
    filter_upwards [Lp.coeFn_neg P, hP] with x h3 h4
    rw [h3, Pi.neg_apply, h4]
    simp [stepFun]
  · intro P hP
    choose f hf hfm hPf using hP
    have hA : Tendsto (fun n => meshAction h₀ τ₀ (f n)) atTop (𝓝 (meshRate h₀ τ₀)) := by
      simp only [hfm]
      exact tendsto_const_nhds
    obtain ⟨k, z, g, hk, hg, hgm, hl⟩ := lemma14_pos (h := fun _ => h₀) (τ := fun _ => τ₀) hh₀
      hτ₀ (fun _ => hh₀) tendsto_const_nhds tendsto_const_nhds hf hA
    let ι : Plane → ℝ × ℝ := fun m => ((m.1 : ℝ), (m.2 : ℝ))
    have hι : Topology.IsClosedEmbedding ι :=
      Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real
    have hstep : ∀ (u : Plane → ℂ) (m : Plane) (x : ℝ × ℝ),
        stepFun 1 u (x + ι m) = stepFun 1 (fun y => u (y + m)) x := fun u m x => by
      simp [stepFun, ι, Int.floor_add_intCast, Prod.add_def]
    have hQ := (hG g hg).coeFn_toLp
    refine ⟨k, fun n => ι (z n), (hG g hg).toLp _, hk, ?_, ?_⟩
    · have e : ∀ n, ‖shiftL (ι (z n)) (P (k n)) - (hG g hg).toLp _‖ ^ 2 =
          mass fun x => f (k n) (x + z n) - g x := fun n => by
        have hmem : Memℓp (fun x => f (k n) (x + z n) - g x) 2 :=
          (actProf_min_shift (hf (k n)) (hfm (k n)) (z n)).1.1.sub hg.1
        have h1 : ⇑(shiftL (ι (z n)) (P (k n)) - (hG g hg).toLp _) =ᵐ[volume]
            stepFun 1 fun x => f (k n) (x + z n) - g x := by
          filter_upwards [Lp.coeFn_sub (shiftL (ι (z n)) (P (k n))) ((hG g hg).toLp _),
            actProf_shift_ae (ι (z n)) (hPf (k n)), hQ] with x h2 h3 h4
          rw [h2, Pi.sub_apply, h3, h4, hstep]
          simp [stepFun]
        rw [actProf_norm_sq h1]
        exact (step_integrals one_pos hmem).2.2.1
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 := (hl.congr fun n => (e n).symm).sqrt
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h2
    · intro φ z' _ hz
      obtain ⟨m, rfl⟩ : z' ∈ Set.range ι :=
        hι.isClosed_range.mem_of_tendsto hz (Eventually.of_forall fun n => ⟨_, rfl⟩)
      obtain ⟨h1, h2⟩ := actProf_min_shift hg hgm (-m)
      refine ⟨_, h1, h2, ?_⟩
      filter_upwards [actProf_shift_ae (-ι m) hQ] with x hx
      have e : -ι m = ι (-m) := by simp [ι]
      rw [hx, e, hstep]
  · intro h ε g
    rw [NearSet, ite_eq_right hh₀.ne']
    have e : ∀ f : Plane → ℂ, ∫⁻ x, ‖stepFun 1 g x - stepFun 1 f x‖ₑ ^ 2 =
        ∑' x, ‖g x - f x‖ₑ ^ 2 := fun f => by
      rw [← actProf_lintegral_stepFun one_ne_zero fun x => g x - f x]
      exact lintegral_congr fun x => by simp [stepFun]
    constructor
    · rintro ⟨f, hf, hm, hd⟩
      have h1 := (hG f hf).coeFn_toLp
      refine ⟨_, ⟨f, hf, hm, h1⟩, ?_⟩
      refine le_of_eq_of_le (lintegral_congr_ae (h1.mono fun x hx => ?_)) ((e f).trans_le hd)
      simp only [hx]
    · rintro ⟨P, ⟨f, hf, hm, hP⟩, hd⟩
      refine ⟨f, hf, hm,
        (e f).symm.trans_le (le_of_eq_of_le (lintegral_congr_ae (hP.mono fun x hx => ?_)) hd)⟩
      simp only [hx]

/-- Both cases: `NearSet` is the distance in `L²(ℝ²)` to a set of unit functions that is symmetric
under the sign and compact modulo translations; the mesh of the step function is `h` for `h₀ = 0`
and `1` otherwise. -/
private lemma actProf_data {h₀ τ₀ : ℝ} (hh₀ : 0 ≤ h₀) (hτ₀ : 0 < τ₀) : ∃ M : Set E₂,
    (∀ P ∈ M, ‖P‖ = 1) ∧ (∀ P ∈ M, -P ∈ M) ∧
    (∀ P : ℕ → E₂, (∀ n, P n ∈ M) → ∃ (k : ℕ → ℕ) (a : ℕ → ℝ × ℝ) (Q : E₂),
      StrictMono k ∧ Tendsto (fun n => shiftL (a n) (P (k n))) atTop (𝓝 Q) ∧
        ∀ (φ : ℕ → ℕ) (z : ℝ × ℝ), StrictMono φ → Tendsto (a ∘ φ) atTop (𝓝 z) →
          shiftL (-z) Q ∈ M) ∧
    ∀ (h ε : ℝ) (g : Plane → ℂ), NearSet h₀ τ₀ h ε g ↔
      ∃ P ∈ M, ∫⁻ x, ‖stepFun (if h₀ = 0 then h else 1) g x - P x‖ₑ ^ 2 ≤
        ENNReal.ofReal (ε ^ 2) := by
  rcases hh₀.eq_or_lt with rfl | hpos
  · simp only [ite_eq_left]
    exact actProf_data_zero hτ₀
  · simp only [ite_eq_right hpos.ne']
    exact actProf_data_pos hpos hτ₀

/-- The condition `NearSet` does not depend on the phase. -/
private lemma actProf_phase {h₀ τ₀ h ε : ℝ} {g : Plane → ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    (hg : NearSet h₀ τ₀ h ε g) : NearSet h₀ τ₀ h ε (c • g) := by
  have e : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  unfold NearSet at hg ⊢
  split_ifs at hg ⊢ with h0
  · obtain ⟨w, w₁, w₂, hw, hd⟩ := hg
    refine ⟨_, _, _, actProf_opt_smul hw hc, le_of_eq_of_le (lintegral_congr fun x => ?_) hd⟩
    have h1 : stepFun h (c • g) x - √τ₀ • (c • w) (√τ₀ • x) =
        c * (stepFun h g x - √τ₀ • w (√τ₀ • x)) := by
      simp only [stepFun, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      ring
    rw [h1, eNorm_mul, e, one_mul]
  · obtain ⟨f, hf, hm, hd⟩ := hg
    obtain ⟨h1, h2⟩ := actProf_min_smul hf hm hc
    refine ⟨_, h1, h2, le_of_eq_of_le (tsum_congr fun x => ?_) hd⟩
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_eq_mul, eNorm_mul, e, one_mul]

/-- The lattice functions whose step function lies in a closed set of `L²` form a Borel set. -/
private lemma actProf_measurableSet {h : ℝ} (hh : h ≠ 0) {S : Set E₂} (hS : IsClosed S) :
    MeasurableSet
      {g : Plane → ℂ | ∃ hg : MemLp (stepFun h g) 2 volume, hg.toLp (stepFun h g) ∈ S} := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun b : {b : E₂ × ℝ // 0 < b.2 ∧ Metric.ball b.1 b.2 ⊆ Sᶜ} => Metric.ball b.val.1 b.val.2)
    fun _ => Metric.isOpen_ball
  have hSc : ∀ p, p ∈ S ↔ ∀ b ∈ T, b.val.2 ≤ ‖p - b.val.1‖ := fun p => by
    constructor
    · intro hp b _
      by_contra h1
      exact b.property.2 (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 h1) hp
    · intro h1
      by_contra hp
      obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 hS.isOpen_compl p hp
      have h3 : p ∈ ⋃ b ∈ T, Metric.ball b.val.1 b.val.2 := by
        rw [hU]
        exact Set.mem_iUnion.2 ⟨⟨(p, r), hr, h2⟩, Metric.mem_ball_self hr⟩
      obtain ⟨b, hb, h4⟩ := Set.mem_iUnion₂.1 h3
      rw [Metric.mem_ball, dist_eq_norm] at h4
      exact (h1 b hb).not_gt h4
  have m : ∀ c : E₂, Measurable fun g : Plane → ℂ => ∫⁻ x, ‖stepFun h g x - c x‖ₑ ^ 2 := fun c =>
    Measurable.lintegral_prod_right'
      (f := fun q : (Plane → ℂ) × (ℝ × ℝ) => ‖stepFun h q.1 q.2 - c q.2‖ₑ ^ 2)
      (((actProf_measurable_stepFun h).sub
        ((Lp.stronglyMeasurable c).measurable.comp measurable_snd)).eNorm.pow_const 2)
  have e : {g : Plane → ℂ | ∃ hg : MemLp (stepFun h g) 2 volume, hg.toLp (stepFun h g) ∈ S} =
      {g | ∑' n, ‖g n‖ₑ ^ 2 < ∞} ∩
        ⋂ b ∈ T, {g | ENNReal.ofReal (b.val.2 ^ 2) ≤ ∫⁻ x, ‖stepFun h g x - b.val.1 x‖ₑ ^ 2} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, ← actProf_memLp_iff hh]
    have e2 : ∀ (hg : MemLp (stepFun h g) 2 volume), ∀ b ∈ T,
        (ENNReal.ofReal (b.val.2 ^ 2) ≤ ∫⁻ x, ‖stepFun h g x - b.val.1 x‖ₑ ^ 2 ↔
          b.val.2 ≤ ‖hg.toLp _ - b.val.1‖) := fun hg b _ => by
      rw [actProf_lintegral_dist hg, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
        pow_le_pow_iff_left₀ b.property.1.le (norm_nonneg _) two_ne_zero]
    constructor
    · rintro ⟨hg, h1⟩
      exact ⟨hg, fun b hb => (e2 hg b hb).2 ((hSc _).1 h1 b hb)⟩
    · rintro ⟨hg, h1⟩
      exact ⟨hg, (hSc _).2 fun b hb => (e2 hg b hb).1 (h1 b hb)⟩
  rw [e]
  refine MeasurableSet.inter ?_
    (MeasurableSet.biInter hT fun b _ => measurableSet_le measurable_const (m _))
  exact measurableSet_lt
    (Measurable.tsum fun n => (measurable_pi_apply n).eNorm.pow_const 2) measurable_const

/-! ### The statements -/

/-- At `h₀ = 1` the condition is the one of Theorem 7 [main:lattice]. -/
theorem nearSet_one (δ h ε : ℝ) (g : Plane → ℂ) : NearSet 1 δ h ε g ↔ NearMinimizer δ ε g := by
  obtain ⟨h1, h2⟩ := meshRate_scale one_pos δ
  simp only [one_pow, inv_one, one_mul] at h1 h2
  rw [NearSet, ite_eq_right one_ne_zero, NearMinimizer]
  simp only [h1, h2]

/-- The condition of (5.8) [pt:shape] is Borel and does not depend on the phase. -/
theorem nearSet_measurable {h₀ τ₀ h ε : ℝ} (hh₀ : 0 ≤ h₀) (hτ₀ : 0 < τ₀) (hε : 0 < ε) :
    MeasurableSet {g | NearSet h₀ τ₀ h ε g} ∧
      ∀ g (c : ℂ), ‖c‖ = 1 → NearSet h₀ τ₀ h ε g → NearSet h₀ τ₀ h ε (c • g) := by
  refine ⟨?_, fun g c hc hg => actProf_phase hc hg⟩
  obtain ⟨M, hn, hneg, hcpt, hiff⟩ := actProf_data hh₀ hτ₀
  set h' : ℝ := if h₀ = 0 then h else 1 with hh'
  rcases eq_or_ne h' 0 with h0 | h0
  · -- the step function on the mesh zero vanishes
    have e : {g | NearSet h₀ τ₀ h ε g} = {_g | NearSet h₀ τ₀ h ε 0} := by
      ext g
      simp only [Set.mem_ofPred_eq, hiff, ← hh', h0]
      simp [stepFun]
    rw [e]
    exact MeasurableSet.const _
  · have e : {g | NearSet h₀ τ₀ h ε g} = {g : Plane → ℂ | ∃ hg : MemLp (stepFun h' g) 2 volume,
        hg.toLp (stepFun h' g) ∈ {p : E₂ | ∃ P ∈ M, ‖p - P‖ ≤ ε}} := by
      ext g
      have key : ∀ (hg : MemLp (stepFun h' g) 2 volume) (P : E₂),
          (∫⁻ x, ‖stepFun h' g x - P x‖ₑ ^ 2 ≤ ENNReal.ofReal (ε ^ 2) ↔
            ‖hg.toLp _ - P‖ ≤ ε) := fun hg P => by
        rw [actProf_lintegral_dist hg, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
          pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero]
      simp only [Set.mem_ofPred_eq, hiff, ← hh']
      constructor
      · rintro ⟨P, hP, hd⟩
        have hg := actProf_memLp_of_dist hd
        exact ⟨hg, P, hP, (key hg P).1 hd⟩
      · rintro ⟨hg, P, hP, hd⟩
        exact ⟨P, hP, (key hg P).2 hd⟩
    rw [e]
    exact actProf_measurableSet h0 (actProf_closed hn hcpt hneg ε)

/-- Lemma 14 [pt:compact] with thresholds, as §5.5 [ext:4.5] uses it: near `(h₀, τ₀)` a normalized
vector whose action is close to the infimum is close to a minimizer. -/
theorem action_stable {h₀ τ₀ γ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) (hγ : 0 < γ) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ h τ : ℝ, 0 < h → h ≤ 1 → |h - h₀| ≤ δ → |τ - τ₀| ≤ δ →
      ∀ f, IsUnitVec f → meshAction h τ f ≤ meshRate h₀ τ₀ + a → NearSet h₀ τ₀ h γ f := by
  by_contra H
  have H' : ∀ a δ : ℝ, 0 < a → 0 < δ → ∃ h τ : ℝ, 0 < h ∧ h ≤ 1 ∧ |h - h₀| ≤ δ ∧ |τ - τ₀| ≤ δ ∧
      ∃ f, IsUnitVec f ∧ meshAction h τ f ≤ meshRate h₀ τ₀ + a ∧ ¬NearSet h₀ τ₀ h γ f := by
    intro a δ ha hδ
    by_contra h1
    exact H ⟨a, δ, ha, hδ, fun h τ hh hh1 hd hdτ f hf hA => by
      by_contra h2
      exact h1 ⟨h, τ, hh, hh1, hd, hdτ, f, hf, hA, h2⟩⟩
  have ha : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose h τ hh0 hh1 hdh hdτ f hf hA hno using fun n : ℕ =>
    H' (1 / ((n : ℝ) + 1)) (min (1 / ((n : ℝ) + 1)) (τ₀ / 2)) (ha n) (lt_min (ha n) (half_pos hτ₀))
  have hτ0 : ∀ n, 0 < τ n := fun n => by
    have h1 := (abs_le.1 ((hdτ n).trans (min_le_right _ _))).1
    linarith
  have hsq : ∀ (u : ℕ → ℝ) (l : ℝ), (∀ n, |u n - l| ≤ 1 / ((n : ℝ) + 1)) →
      Tendsto u atTop (𝓝 l) := fun u l hu =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hu
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hh : Tendsto h atTop (𝓝 h₀) := hsq h h₀ fun n => (hdh n).trans (min_le_left _ _)
  have hτ : Tendsto τ atTop (𝓝 τ₀) := hsq τ τ₀ fun n => (hdτ n).trans (min_le_left _ _)
  have hrate : Tendsto (fun n => meshRate (h n) (τ n)) atTop (𝓝 (meshRate h₀ τ₀)) :=
    (meshRate_continuousOn (h₀, τ₀) ⟨⟨hh₀, hh₀'⟩, hτ₀⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hh.prodMk_nhds hτ,
        Eventually.of_forall fun n => ⟨⟨(hh0 n).le, hh1 n⟩, hτ0 n⟩⟩)
  have hlim : Tendsto (fun n => meshAction (h n) (τ n) (f n)) atTop (𝓝 (meshRate h₀ τ₀)) := by
    have h1 : Tendsto (fun n : ℕ => meshRate h₀ τ₀ + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (meshRate h₀ τ₀)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (meshRate h₀ τ₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hrate h1
      (fun n => (meshRate_le (hh0 n) (hτ0 n) (hf n).1).1 (hf n)) hA
  rcases hh₀.eq_or_lt with rfl | hpos
  · obtain ⟨k, z, g, g₁, g₂, -, hg, hl⟩ := lemma14_mesh hτ₀ hh0 hh hτ hf hlim
    obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds (pow_pos hγ 2))).exists
    refine hno (k n) ?_
    rw [NearSet, ite_eq_left rfl]
    refine ⟨_, _, _, actProf_opt_shift hg (-(√τ₀ • z n)), ?_⟩
    have hmem : MemLp (fun x => stepFun (h (k n)) (f (k n)) (x + z n) - √τ₀ • g (√τ₀ • x)) 2 :=
      ((step_integrals (hh0 (k n)) (hf (k n)).1).1.comp_measurePreserving
          (actProf_mp (z n))).sub
        ((memH_dilate hg.1 (Real.sqrt_pos.2 hτ₀)).1.const_smul (√τ₀))
    rw [← lintegral_add_right_eq_self _ (z n)]
    refine le_of_eq_of_le (lintegral_congr fun x => ?_)
      ((actProf_lintegral_sq hmem).trans_le (ENNReal.ofReal_le_ofReal hn.le))
    rw [smul_add, add_neg_cancel_right]
  · obtain ⟨k, z, g, -, hg, hgm, hl⟩ := lemma14_pos hpos hτ₀ hh0 hh hτ hf hlim
    obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds (pow_pos hγ 2))).exists
    refine hno (k n) ?_
    rw [NearSet, ite_eq_right hpos.ne']
    obtain ⟨h1, h2⟩ := actProf_min_shift hg hgm (-z n)
    refine ⟨_, h1, h2, ?_⟩
    have hmem : Memℓp (fun x => f (k n) (x + z n) - g x) 2 :=
      (actProf_memℓp.2 ((Equiv.addRight (z n)).summable_iff.2
        (actProf_memℓp.1 (hf (k n)).1))).sub hg.1
    rw [← (Equiv.addRight (z n)).tsum_eq]
    refine le_of_eq_of_le (tsum_congr fun x => ?_)
      ((actProf_tsum_enorm hmem).trans_le (ENNReal.ofReal_le_ofReal hn.le))
    simp only [Equiv.coe_addRight, add_neg_cancel_right]

/-- Uniform tightness of the minimizers, end of §5.5 [ext:4.5]: a vector near the set of minimizers
has half of its mass in one ball of radius `R / h`. -/
theorem nearSet_radius {h₀ τ₀ : ℝ} (hh₀ : 0 ≤ h₀) (hh₀' : h₀ ≤ 1) (hτ₀ : 0 < τ₀) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → |h - h₀| ≤ δ → ∀ g, IsUnitVec g →
      NearSet h₀ τ₀ h (1 / 10) g → planeHalfMassWithin g (R / h) := by
  obtain ⟨M, hn, -, hcpt, hiff⟩ := actProf_data hh₀ hτ₀
  obtain ⟨R, hR, htight⟩ := actProf_tight hn hcpt
  refine ⟨R + 1, 1, by linarith, one_pos, fun h hh hh1 _ g hg hnear => ?_⟩
  obtain ⟨P, hP, hd⟩ := (hiff h (1 / 10) g).1 hnear
  obtain ⟨c, hc⟩ := htight P hP
  set h' : ℝ := if h₀ = 0 then h else 1 with hh'
  have hle : h ≤ h' := by
    rw [hh']
    split_ifs
    exacts [le_rfl, hh1]
  have h'1 : h' ≤ 1 := by
    rw [hh']
    split_ifs
    exacts [hh1, le_rfl]
  have h'0 : 0 < h' := hh.trans_le hle
  have hG : MemLp (stepFun h' g) 2 := (step_integrals h'0 hg.1).1
  have h1 : ‖hG.toLp _ - P‖ ^ 2 ≤ (1 / 10) ^ 2 := by
    rwa [actProf_lintegral_dist hG, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hd
  have h2 : ∫ x, ‖P x - stepFun h' g x‖ ^ 2 = ‖hG.toLp _ - P‖ ^ 2 := by
    rw [norm_sub_rev]
    refine (actProf_norm_sq ?_).symm
    filter_upwards [Lp.coeFn_sub P (hG.toLp _), hG.coeFn_toLp] with x h3 h4
    rw [h3, Pi.sub_apply, h4]
  have h3 := actProf_young (Lp.memLp P) hG (Metric.closedBall c R)
  have h4 : (1 : ℝ) / 2 ≤ ∫ x in Metric.closedBall c R, ‖stepFun h' g x‖ ^ 2 := by linarith
  -- the cells that meet the square lie in a lattice ball
  set z : Plane := (⌊c.1 / h'⌋, ⌊c.2 / h'⌋) with hz
  set g' : Plane → ℂ := fun y => if (planeDist y z : ℝ) ≤ (R + 1) / h then g y else 0 with hg'
  have hmem : Memℓp g' 2 := by
    refine actProf_memℓp.2 (Summable.of_nonneg_of_le (fun _ => by positivity) (fun y => ?_)
      (actProf_memℓp.1 hg.1))
    simp only [hg']
    split_ifs
    · exact le_rfl
    · simp
  have hcell : ∀ x ∈ Metric.closedBall c R, stepFun h' g x = stepFun h' g' x := by
    intro x hx
    have h5 : ∀ s t : ℝ, |s - t| ≤ R →
        (((⌊s / h'⌋ - ⌊t / h'⌋).natAbs : ℕ) : ℝ) ≤ (R + 1) / h := fun s t hst => by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      refine le_trans ?_ (div_le_div_of_nonneg_left (by linarith) hh hle)
      have h7 : |s / h' - t / h'| ≤ R / h' := by
        rw [← sub_div, abs_div, abs_of_pos h'0]
        exact div_le_div_of_nonneg_right hst h'0.le
      have h8 : 1 ≤ 1 / h' := (le_div_iff₀ h'0).2 (by rwa [one_mul])
      rw [add_div, abs_le]
      rw [abs_le] at h7
      constructor <;> linarith [Int.floor_le (s / h'), Int.lt_floor_add_one (s / h'),
        Int.floor_le (t / h'), Int.lt_floor_add_one (t / h'), h7.1, h7.2]
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hx
    have h9 : (planeDist (⌊x.1 / h'⌋, ⌊x.2 / h'⌋) z : ℝ) ≤ (R + 1) / h := by
      rw [planeDist, Nat.cast_max]
      exact max_le (h5 _ _ hx.1) (h5 _ _ hx.2)
    simp only [stepFun, hg', ite_eq_left h9]
  have h5 : ∫ x in Metric.closedBall c R, ‖stepFun h' g x‖ ^ 2 ≤ mass g' := by
    rw [← (step_integrals h'0 hmem).2.2.1, cMass,
      setIntegral_congr_fun measurableSet_closedBall (g := fun x => ‖stepFun h' g' x‖ ^ 2)
        fun x hx => by simp only [hcell x hx]]
    exact setIntegral_le_integral ((step_integrals h'0 hmem).1.integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun _ => by positivity)
  refine ⟨z, h4.trans (h5.trans_eq (tsum_congr fun y => ?_))⟩
  simp only [hg']
  split_ifs <;> simp

end

end AndersonEdge
