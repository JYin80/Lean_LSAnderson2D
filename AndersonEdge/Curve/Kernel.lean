module

public import AndersonEdge.Curve.Field
public import AndersonEdge.Curve.Torus

/-!
# The intensity kernel on the space of curves

The kernel `μ_{h,s}(v)` on `𝒞` with the values (69.4) [disp:limit:4], and the local weight at the
end of §69.3 [ss:limit:3].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The local weight `w(f) = ‖P_X f‖² / (h² #X)`, end of §69.3 [ss:limit:3]. -/
def localWeight (h : ℝ) (X : Finset (Site l)) (ψ : Site l → ℂ) : ℝ≥0∞ :=
  (∑ x ∈ X, ‖ψ x‖ₑ ^ 2) / ENNReal.ofReal (h ^ 2 * X.card)

/-- The kernel `μ_{h,s}(v)` on `𝒞` for the periodic square of scaled side `s = lh`,
§69.3 [ss:limit:3]: the measure with the values (69.4) [disp:limit:4]. -/
def curveKernel (sg h : ℝ) (l : ℕ) [NeZero l] (v : ℝ) : Measure Curve :=
  Classical.epsilon fun μ : Measure Curve => ∀ H : Curve → ℝ≥0∞, Measurable H →
    ∫⁻ F, H F ∂μ = kernelNu (l := l) sg h v fun _ ψ => H (torusCurve h ψ)

/-- The right side of (69.4) [disp:limit:4] is countably additive in the mark. -/
theorem kernelNu_tsum {sg h : ℝ} (hh : 0 < h) (v : ℝ)
    {g : ℕ → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞} (hg : ∀ n, IsMark (g n)) :
    kernelNu sg h v (fun U ψ => ∑' n, g n U ψ) = ∑' n, kernelNu sg h v (g n) := by
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  unfold kernelNu
  rw [ENNReal.tsum_mul_left]
  refine congrArg (ENNReal.ofReal ((l * h) ^ 2)⁻¹ * ·) ?_
  set d : ℝ → ℝ≥0∞ := fun e => ENNReal.ofReal
    (l * h * ProbabilityTheory.gaussianPDFReal 0 1 (l * h * (v - branchCoord sg h e))) with hd
  have hdm : Measurable d := by
    rw [hd]
    unfold branchCoord
    fun_prop
  have hph : ∀ n (U : Site l → ℝ) e ψ (c : ℂ), ‖c‖ = 1 → d e * g n U (c • ψ) = d e * g n U ψ :=
    fun n U e ψ c hc => by rw [(hg n).phase U ψ c hc]
  have hm : ∀ n, AEMeasurable (fun ω => torusSum (invDisorder h) Set.univ
      (fun e ψ => d e * g n (centreOn Finset.univ ω) ψ) (centreOn Finset.univ ω)) (noiseLaw l) :=
    fun n => (aemeasurable_torusSum_field hM MeasurableSet.univ (g := fun U e ψ => d e * g n U ψ)
      ((hdm.comp (measurable_fst.comp measurable_snd)).mul
        ((hg n).meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
      (hph n)).2
  rw [← lintegral_tsum hm]
  refine lintegral_congr_ae ((ae_frame_centred (l := l) hM).mono fun ω hω => ?_)
  obtain ⟨w, U, hf⟩ := hω.2
  have hsum : ∀ e ψ (c : ℂ), ‖c‖ = 1 →
      d e * ∑' n, g n (centreOn Finset.univ ω) (c • ψ) =
        d e * ∑' n, g n (centreOn Finset.univ ω) ψ := fun e ψ c hc => by
    rw [tsum_congr fun n => (hg n).phase (centreOn Finset.univ ω) ψ c hc]
  dsimp only
  rw [torusSum_eq_frame hf Set.univ hsum]
  have hterm := fun n => torusSum_eq_frame hf Set.univ
    (g := fun e ψ => d e * g n (centreOn Finset.univ ω) ψ) (hph n (centreOn Finset.univ ω))
  simp only [hterm, Set.mem_univ, ite_true]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact Finset.sum_congr rfl fun j _ => ENNReal.tsum_mul_left.symm

/-- The right side of (69.4) [disp:limit:4] is finite for a bounded mark. -/
theorem kernelNu_lt_top (sg h v : ℝ)
    {g : (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞} {B : ℝ≥0∞} (hB : B < ⊤) (hg : ∀ U ψ, g U ψ ≤ B) :
    kernelNu sg h v g < ⊤ := by
  have : IsProbabilityMeasure (noiseLaw l) := by unfold noiseLaw; infer_instance
  have hpdf : ∀ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x ≤ 1 := fun x => by
    have h1 : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) := by
      rw [NNReal.coe_one, mul_one, Real.one_le_sqrt]
      linarith [Real.pi_gt_three]
    have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
      positivity
    unfold ProbabilityTheory.gaussianPDFReal
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ h1)).trans h2
  have hd : ∀ x : ℝ, ENNReal.ofReal (l * h * ProbabilityTheory.gaussianPDFReal 0 1 x) ≤
      ENNReal.ofReal |(l : ℝ) * h| := fun x => by
    refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hpdf x)
  have hb : ∀ ω : Site l → ℝ, torusSum (invDisorder h) Set.univ (fun e ψ =>
      ENNReal.ofReal (l * h * ProbabilityTheory.gaussianPDFReal 0 1
        (l * h * (v - branchCoord sg h e))) * g (centreOn Finset.univ ω) ψ)
        (centreOn Finset.univ ω) ≤ (l : ℝ≥0∞) ^ 2 * (ENNReal.ofReal |(l : ℝ) * h| * B) :=
    fun ω => torusSum_le _ _ (fun _ _ => mul_le_mul' (hd _) (hg _ _)) _
  unfold kernelNu
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono hb).trans_lt ?_)
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top l))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)

/-- A finite constant factor of the mark leaves the right side of (69.4) [disp:limit:4]. -/
private theorem kernel_const_mul {sg h : ℝ} (v : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞) :
    kernelNu sg h v (fun U ψ => c * g U ψ) = c * kernelNu sg h v g := by
  unfold kernelNu torusSum
  have e : ∀ ω : Site l → ℝ, (∑' e : ℝ, ⨆ (ψ : Site l → ℂ) (_ : e ∈ Set.univ ∧ TorusState
      (invDisorder h) (centreOn Finset.univ ω) e ψ), ENNReal.ofReal (l * h *
        ProbabilityTheory.gaussianPDFReal 0 1 (l * h * (v - branchCoord sg h e))) *
          (c * g (centreOn Finset.univ ω) ψ)) =
      c * ∑' e : ℝ, ⨆ (ψ : Site l → ℂ) (_ : e ∈ Set.univ ∧ TorusState
      (invDisorder h) (centreOn Finset.univ ω) e ψ), ENNReal.ofReal (l * h *
        ProbabilityTheory.gaussianPDFReal 0 1 (l * h * (v - branchCoord sg h e))) *
          g (centreOn Finset.univ ω) ψ := fun ω => by
    simp only [← ENNReal.tsum_mul_left, ENNReal.mul_iSup]
    refine tsum_congr fun e => iSup_congr fun ψ => iSup_congr fun _ => ?_
    ring
  simp only [e]
  rw [lintegral_const_mul' _ _ hc]
  ring

/-- The indicator of a disjoint union is the sum of the indicators. -/
private theorem kernel_indicator_iUnion {α : Type*} {f : ℕ → Set α}
    (hd : Pairwise (Function.onFun Disjoint f)) (x : α) :
    (⋃ i, f i).indicator (1 : α → ℝ≥0∞) x = ∑' i, (f i).indicator (1 : α → ℝ≥0∞) x := by
  by_cases hx : x ∈ ⋃ i, f i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    rw [Set.indicator_of_mem hx, tsum_eq_single i fun j hj => Set.indicator_of_notMem
      (fun hj' => Set.disjoint_left.1 (hd hj) hj' hi) _, Set.indicator_of_mem hi]
  · rw [Set.indicator_of_notMem hx, tsum_eq_zero_iff.2 fun i =>
      Set.indicator_of_notMem
      (fun hi => hx (Set.mem_iUnion.2 ⟨i, hi⟩)) _]

/-- The kernel on `𝒞` exists, is finite, and has the values (69.4) [disp:limit:4]. -/
theorem curveKernel_spec (sg : ℝ) {h : ℝ} (hh : 0 < h) (v : ℝ) :
    IsFiniteMeasure (curveKernel sg h l v) ∧ ∀ H : Curve → ℝ≥0∞, Measurable H →
      ∫⁻ F, H F ∂curveKernel sg h l v = kernelNu (l := l) sg h v fun _ ψ => H (torusCurve h ψ) := by
  let m : (Curve → ℝ≥0∞) → ℝ≥0∞ := fun H => kernelNu (l := l) sg h v fun _ ψ => H (torusCurve h ψ)
  have hmark : ∀ {H : Curve → ℝ≥0∞}, Measurable H →
      IsMark fun (_ : Site l → ℝ) ψ => H (torusCurve h ψ) := fun hH =>
    ⟨hH.comp ((measurable_torusCurve hh).comp measurable_snd), fun _ ψ c hc => congrArg _
      (torusCurve_congr h fun x => by rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])⟩
  have hts : ∀ G : ℕ → Curve → ℝ≥0∞, (∀ n, Measurable (G n)) →
      m (fun F => ∑' n, G n F) = ∑' n, m (G n) := fun G hG =>
    kernelNu_tsum hh v fun n => hmark (hG n)
  have hc : ∀ (c : ℝ≥0∞) (_ : c ≠ ⊤) (H : Curve → ℝ≥0∞), m (fun F => c * H F) = c * m H :=
    fun c hc H => kernel_const_mul v c hc _
  have h0 : m (fun _ => 0) = 0 := by
    have := hc 0 ENNReal.zero_ne_top fun _ => 0
    simpa only [zero_mul] using this
  have hadd : ∀ {f g : Curve → ℝ≥0∞}, Measurable f → Measurable g →
      m (fun F => f F + g F) = m f + m g := by
    intro f g hf hg
    let G : ℕ → Curve → ℝ≥0∞ := fun n => if n = 0 then f else if n = 1 then g else fun _ => 0
    have hG : ∀ n, Measurable (G n) := fun n => by
      simp only [G]
      split_ifs
      exacts [hf, hg, measurable_const]
    have hz : ∀ n ∉ Finset.range 2, G n = fun _ => 0 := fun n hn => by
      have h2 := Finset.mem_range.not.1 hn
      simp only [G]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have e1 : (fun F => ∑' n, G n F) = fun F => f F + g F := by
      funext F
      rw [tsum_eq_sum (s := Finset.range 2) fun n hn => by rw [hz n hn], Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [G, ↓reduceIte, one_ne_zero]
    have e2 := hts G hG
    rw [e1, tsum_eq_sum (s := Finset.range 2) fun n hn => by rw [hz n hn, h0],
      Finset.sum_range_succ, Finset.sum_range_one] at e2
    simpa only [G, ↓reduceIte, one_ne_zero] using e2
  let μ : Measure Curve := Measure.ofMeasurable (fun s _ => m (s.indicator 1))
    (by rw [Set.indicator_empty]; exact h0)
    (fun f hf hd => by
      rw [← hts _ fun n => measurable_one.indicator (hf n)]
      exact congrArg m (funext fun F => kernel_indicator_iUnion hd F))
  have hμ : ∀ s, MeasurableSet s → μ s = m (s.indicator 1) := fun s hs =>
    Measure.ofMeasurable_apply s hs
  have hsimple : ∀ f : SimpleFunc Curve NNReal,
      ∫⁻ F, (f F : ℝ≥0∞) ∂μ = m fun F => (f F : ℝ≥0∞) := by
    intro f
    induction f using SimpleFunc.induction with
    | const c hs =>
      rename_i s
      have e : (fun F => ((SimpleFunc.piecewise s hs (SimpleFunc.const Curve c)
          (SimpleFunc.const Curve 0) F : NNReal) : ℝ≥0∞)) =
          fun F => (c : ℝ≥0∞) * s.indicator 1 F := by
        funext F
        by_cases hF : F ∈ s <;> simp [hF]
      rw [e, hc _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        lintegral_indicator_one hs, hμ s hs]
    | add hd hf hg =>
      rename_i f g
      have e : (fun F => ((f + g) F : ℝ≥0∞)) = fun F => (f F : ℝ≥0∞) + (g F : ℝ≥0∞) := by
        funext F
        simp
      rw [e, lintegral_add_left f.measurable.coe_nnreal_ennreal, hf, hg,
        hadd f.measurable.coe_nnreal_ennreal g.measurable.coe_nnreal_ennreal]
  have hex : ∃ μ : Measure Curve, ∀ H : Curve → ℝ≥0∞, Measurable H → ∫⁻ F, H F ∂μ = m H := by
    refine ⟨μ, fun H hH => ?_⟩
    have e : H = fun F => ∑' n, (SimpleFunc.eapproxDiff H n F : ℝ≥0∞) :=
      funext fun F => (SimpleFunc.tsum_eapproxDiff H hH F).symm
    rw [e, hts _ fun n => (SimpleFunc.eapproxDiff H n).measurable.coe_nnreal_ennreal,
      lintegral_tsum fun n =>
        (SimpleFunc.eapproxDiff H n).measurable.coe_nnreal_ennreal.aemeasurable]
    exact tsum_congr fun n => hsimple _
  have hspec : ∀ H : Curve → ℝ≥0∞, Measurable H → ∫⁻ F, H F ∂curveKernel sg h l v = m H :=
    Classical.epsilon_spec hex
  refine ⟨⟨?_⟩, hspec⟩
  rw [← lintegral_one, hspec (fun _ => 1) measurable_const]
  exact kernelNu_lt_top sg h v ENNReal.one_lt_top fun _ _ => le_rfl

/-- **The local weight, end of §69.3 [ss:limit:3].** For a mark that is invariant under translations
the factor `s⁻²` may be replaced by `w(f)`, in the sums over a Borel set and in the smooth version,
also for reversed bonds. -/
theorem localWeight_eq {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {J : Set ℝ}
    (hJ : MeasurableSet J) {g : (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞} (hg : IsMark g)
    (hs : ∀ U ψ (a : Site l), g (fun y => U (y + a)) (fun y => ψ (y + a)) = g U ψ)
    {X : Finset (Site l)} (hX : X.Nonempty) :
    (∫⁻ ω, torusSum (invDisorder h) (branchSet sg h J)
        (fun _ ψ => localWeight h X ψ * g (centreOn Finset.univ ω) ψ) ω ∂noiseLaw l =
      ENNReal.ofReal ((l * h) ^ 2)⁻¹ * ∫⁻ ω, torusSum (invDisorder h) (branchSet sg h J)
        (fun _ ψ => g (centreOn Finset.univ ω) ψ) ω ∂noiseLaw l) ∧
    ∀ v : ℝ, ENNReal.ofReal ((l * h) ^ 2) *
      kernelNu sg h v (fun U ψ => localWeight h X ψ * g U ψ) = kernelNu sg h v g := by
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hX0 : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hJ' := (measurableSet_branchSet_iff hsg hh J).2 hJ
  -- one weight, with a factor that depends on the energy
  have key : ∀ (q : ℝ → ℝ≥0∞) (_ : Measurable q) (S : Set ℝ) (_ : MeasurableSet S),
      ∫⁻ ω, torusSum (invDisorder h) S (fun e ψ => localWeight h X ψ *
          (q e * g (centreOn Finset.univ ω) ψ)) ω ∂noiseLaw l =
        ENNReal.ofReal ((l * h) ^ 2)⁻¹ * ∫⁻ ω, torusSum (invDisorder h) S
          (fun e ψ => q e * g (centreOn Finset.univ ω) ψ) ω ∂noiseLaw l ∧
      ∫⁻ ω, torusSum (invDisorder h) S (fun e ψ => localWeight h X ψ *
          (q e * g (centreOn Finset.univ ω) ψ)) (centreOn Finset.univ ω) ∂noiseLaw l =
        ENNReal.ofReal ((l * h) ^ 2)⁻¹ * ∫⁻ ω, torusSum (invDisorder h) S
          (fun e ψ => q e * g (centreOn Finset.univ ω) ψ) (centreOn Finset.univ ω) ∂noiseLaw l := by
    intro q hq S hS
    let k : (Site l → ℝ) → ℝ → (Site l → ℂ) → ℝ≥0∞ := fun U e ψ => q e * g U ψ
    have hk : Measurable fun p : (Site l → ℝ) × ℝ × (Site l → ℂ) => k p.1 p.2.1 p.2.2 :=
      (hq.comp (measurable_fst.comp measurable_snd)).mul
        (hg.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    have hkp : ∀ U e ψ (c : ℂ), ‖c‖ = 1 → k U e (c • ψ) = k U e ψ := fun U e ψ c hc => by
      simp only [k, hg.phase U ψ c hc]
    have hks : ∀ U e ψ (a : Site l), k (fun y => U (y + a)) e (fun y => ψ (y + a)) = k U e ψ :=
      fun U e ψ a => by simp only [k, hs]
    have hxp : ∀ (x : Site l) U e ψ (c : ℂ), ‖c‖ = 1 →
        ‖(c • ψ) x‖ₑ ^ 2 * k U e (c • ψ) = ‖ψ x‖ₑ ^ 2 * k U e ψ := fun x U e ψ c hc => by
      have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
      rw [hkp U e ψ c hc, Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]
    have hxm : ∀ x : Site l, Measurable fun p : (Site l → ℝ) × ℝ × (Site l → ℂ) =>
        ‖p.2.2 x‖ₑ ^ 2 * k p.1 p.2.1 p.2.2 := fun x =>
      (((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd)).eNorm.pow_const 2).mul hk
    set κ : ℝ≥0∞ := (ENNReal.ofReal (h ^ 2 * X.card))⁻¹ with hκ
    have hκt : κ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hsum : ∀ (V U : Site l → ℝ), (∃ (v : Site l → ℝ) (Y : Matrix (Site l) (Site l) ℂ),
        simpleFrame (invDisorder h) V v Y) →
        torusSum (invDisorder h) S (fun e ψ => localWeight h X ψ * k U e ψ) V =
          κ * ∑ x ∈ X, torusSum (invDisorder h) S (fun e ψ => ‖ψ x‖ₑ ^ 2 * k U e ψ) V := by
      rintro V U ⟨v, Y, hf⟩
      have hw : ∀ e ψ (c : ℂ), ‖c‖ = 1 →
          localWeight h X (c • ψ) * k U e (c • ψ) = localWeight h X ψ * k U e ψ := by
        intro e ψ c hc
        have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
        simp only [localWeight, hkp U e ψ c hc, Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]
      rw [torusSum_eq_frame hf S hw,
        Finset.sum_congr rfl fun x _ => torusSum_eq_frame hf S (hxp x U), Finset.sum_comm,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp only [localWeight, div_eq_mul_inv, ← hκ, ← Finset.sum_mul]
        ring
      · simp
    have hnum : κ * (X.card * ((l : ℝ≥0∞) ^ 2)⁻¹) = ENNReal.ofReal ((l * h) ^ 2)⁻¹ := by
      rw [hκ, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast X.card,
        ← ENNReal.ofReal_natCast l, ← ENNReal.ofReal_pow hl.le,
        ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal (by field_simp)
    have h3 : ∀ x : Site l,
        AEMeasurable (fun ω => torusSum (invDisorder h) S
          (fun e ψ => ‖ψ x‖ₑ ^ 2 * k (centreOn Finset.univ ω) e ψ) ω) (noiseLaw l) ∧
        AEMeasurable (fun ω => torusSum (invDisorder h) S
          (fun e ψ => ‖ψ x‖ₑ ^ 2 * k (centreOn Finset.univ ω) e ψ) (centreOn Finset.univ ω))
            (noiseLaw l) := fun x =>
      aemeasurable_torusSum_field hM hS (g := fun U e ψ => ‖ψ x‖ₑ ^ 2 * k U e ψ) (hxm x) (hxp x)
    have hae := ae_frame_centred (l := l) hM
    have hsite := fun x => lintegral_torusSum_field_site hM hS hk hkp hks x
    constructor
    · rw [lintegral_congr_ae (hae.mono fun ω hω => hsum ω (centreOn Finset.univ ω) hω.1),
        lintegral_const_mul' _ _ hκt,
        lintegral_finsetSum' X fun x _ => (h3 x).1,
        Finset.sum_congr rfl fun x _ => (hsite x).1, Finset.sum_const, nsmul_eq_mul,
        ← hnum, div_eq_mul_inv]
      ring
    · rw [lintegral_congr_ae (hae.mono fun ω hω => hsum _ (centreOn Finset.univ ω) hω.2),
        lintegral_const_mul' _ _ hκt,
        lintegral_finsetSum' X fun x _ => (h3 x).2,
        Finset.sum_congr rfl fun x _ => (hsite x).2, Finset.sum_const, nsmul_eq_mul,
        ← hnum, div_eq_mul_inv]
      ring
  refine ⟨by simpa only [one_mul] using (key (fun _ => 1) measurable_const _ hJ').1, fun v => ?_⟩
  have hq : Measurable fun e : ℝ => ENNReal.ofReal
      (l * h * ProbabilityTheory.gaussianPDFReal 0 1 (l * h * (v - branchCoord sg h e))) := by
    unfold branchCoord
    fun_prop
  have h2 := (key _ hq Set.univ MeasurableSet.univ).2
  have e : ∀ ω : Site l → ℝ, (fun (e : ℝ) (ψ : Site l → ℂ) => ENNReal.ofReal
      (l * h * ProbabilityTheory.gaussianPDFReal 0 1 (l * h * (v - branchCoord sg h e))) *
        (localWeight h X ψ * g (centreOn Finset.univ ω) ψ)) = fun e ψ => localWeight h X ψ *
      (ENNReal.ofReal (l * h * ProbabilityTheory.gaussianPDFReal 0 1
        (l * h * (v - branchCoord sg h e))) * g (centreOn Finset.univ ω) ψ) := fun ω => by
    funext e ψ
    ring
  unfold kernelNu
  simp only [e]
  rw [h2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

end AndersonEdge
