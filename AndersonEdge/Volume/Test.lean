module

public import AndersonEdge.Curve.Smooth
public import AndersonEdge.Volume.Compare

/-!
# The kernel against energy tests

The integrated form of (69.4) [disp:limit:4] for a Borel weight of the energy in place of a Borel
set, with the local weight, and the real mean of a test of the curve with its derivatives in the
energy.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- A Borel function of the curve of a state is a mark in the sense of (69.4) [disp:limit:4]. -/
private theorem test_mark {β : Type*} [MeasurableSpace β] {h : ℝ} (hh : 0 < h) {H : Curve → β}
    (hH : Measurable H) : IsMark fun (_ : Site l → ℝ) (ψ : Site l → ℂ) => H (torusCurve h ψ) :=
  ⟨hH.comp ((measurable_torusCurve hh).comp measurable_snd), fun _ ψ c hc => congrArg H
    (torusCurve_congr h fun x => by rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul])⟩

omit [NeZero l] in
/-- The local weight, end of §69.3 [ss:limit:3], is a Borel function of the state. -/
private theorem test_weight_meas (h : ℝ) (X : Finset (Site l)) :
    Measurable (localWeight h X : (Site l → ℂ) → ℝ≥0∞) := by
  unfold localWeight
  exact (Finset.measurable_sum _ fun x _ => (measurable_pi_apply x).eNorm.pow_const 2).div_const _

omit [NeZero l] in
/-- The local weight, end of §69.3 [ss:limit:3], does not depend on the phase of the state. -/
private theorem test_weight_phase (h : ℝ) (X : Finset (Site l)) (ψ : Site l → ℂ) {c : ℂ}
    (hc : ‖c‖ = 1) : localWeight h X (c • ψ) = localWeight h X ψ := by
  have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  simp only [localWeight, Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]

/-- The right side of (69.4) [disp:limit:4] for a mark bounded by one is a Borel function of the
energy: it is the real mean, which is continuous. -/
private theorem test_measurable_bounded {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {g : (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞} (hg : IsMark g) (hb : ∀ U ψ, g U ψ ≤ 1) :
    Measurable fun v => kernelNu sg h v g := by
  have hne : ∀ U ψ, g U ψ ≠ ⊤ := fun U ψ => ((hb U ψ).trans_lt ENNReal.one_lt_top).ne
  have hG : IsMark fun U ψ => (g U ψ).toReal :=
    ⟨hg.meas.ennreal_toReal, fun U ψ c hc => by rw [hg.phase U ψ c hc]⟩
  have hB : ∀ U ψ, |(g U ψ).toReal| ≤ 1 := fun U ψ => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hb U ψ)
  have hc := (kernelMean_frame hsg hh hG hB).1.continuous
  have e : (fun v => kernelNu sg h v g) =
      fun v => ENNReal.ofReal (kernelMean sg h (fun U ψ => (g U ψ).toReal) v) := by
    funext v
    have h0 : kernelNu (l := l) sg h v (fun _ _ => 0) = 0 := by simp [kernelNu, torusSum]
    have h1 : (fun U ψ => ENNReal.ofReal (g U ψ).toReal) = g :=
      funext₂ fun U ψ => ENNReal.ofReal_toReal (hne U ψ)
    have h2 : (fun U ψ => ENNReal.ofReal (-(g U ψ).toReal)) = fun _ _ => 0 :=
      funext₂ fun U ψ => ENNReal.ofReal_of_nonpos (neg_nonpos.2 ENNReal.toReal_nonneg)
    unfold kernelMean
    rw [h1, h2, h0, ENNReal.toReal_zero, sub_zero,
      ENNReal.ofReal_toReal (kernelNu_lt_top sg h v ENNReal.one_lt_top hb).ne]
  rw [e]
  exact ENNReal.measurable_ofReal.comp hc.measurable

/-- The right side of (69.4) [disp:limit:4] for a mark with values in `[0, ∞]` is a Borel function
of the energy. -/
private theorem test_measurable {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {g : (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞} (hg : IsMark g) :
    Measurable fun v => kernelNu sg h v g := by
  -- the slices of the mark between the levels `n` and `n + 1`
  let t : ℕ → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞ := fun n U ψ =>
    min (g U ψ) ((n + 1 : ℕ) : ℝ≥0∞) - min (g U ψ) (n : ℝ≥0∞)
  have ht : ∀ n, IsMark (t n) := fun n =>
    ⟨(hg.meas.min measurable_const).sub (hg.meas.min measurable_const),
      fun U ψ c hc => by simp only [t, hg.phase U ψ c hc]⟩
  have ht1 : ∀ n U ψ, t n U ψ ≤ 1 := fun n U ψ => by
    refine tsub_le_iff_left.2 ?_
    rw [← min_add_add_right, Nat.cast_add_one]
    exact min_le_min le_self_add le_rfl
  have hs : (fun U ψ => ∑' n, t n U ψ) = g := by
    funext U ψ
    have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, t n U ψ = min (g U ψ) (N : ℝ≥0∞) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        exact add_tsub_cancel_of_le (min_le_min le_rfl (Nat.cast_le.2 N.le_succ))
    rw [ENNReal.tsum_eq_iSup_nat]
    simp only [hsum]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have e : (fun v => kernelNu sg h v g) = fun v => ∑' n, kernelNu sg h v (t n) := by
    funext v
    rw [← kernelNu_tsum hh v ht, hs]
  rw [e]
  exact Measurable.tsum fun n => test_measurable_bounded hsg hh (ht n) (ht1 n)

/-- (69.4) [disp:limit:4] integrated against a Borel function `z ≥ 0` of the energy, for every mark
of the state and of the centred field. -/
theorem lintegral_kernelNu_test {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {z : ℝ → ℝ≥0∞}
    (hz : Measurable z) {g : (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞} (hg : IsMark g) :
    ∫⁻ v, z v * kernelNu sg h v g = ENNReal.ofReal ((l * h) ^ 2)⁻¹ *
      ∫⁻ ω, torusSum (invDisorder h) Set.univ (fun e ψ => z (branchCoord sg h e) *
        g (centreOn Finset.univ ω) ψ) ω ∂noiseLaw l := by
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hK := test_measurable (l := l) hsg hh hg
  have frame : ∀ᵐ ω ∂noiseLaw l, ∃ (w : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ),
      simpleFrame (invDisorder h) ω w U := (ae_frame_centred (l := l) hM).mono fun _ h => h.1
  -- the sum over the states as a sum over the columns of a frame
  have cols : ∀ {ω w : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ},
      simpleFrame (invDisorder h) ω w U → ∀ y : ℝ → ℝ≥0∞,
      torusSum (invDisorder h) Set.univ (fun e ψ => y (branchCoord sg h e) *
          g (centreOn Finset.univ ω) ψ) ω =
        ∑ j, y (branchCoord sg h (w j)) * g (centreOn Finset.univ ω) (fun x => U x j) := by
    intro ω w U hf y
    rw [torusSum_eq_frame hf Set.univ fun e ψ c hc => by rw [hg.phase _ ψ c hc]]
    simp only [Set.mem_univ, ite_true]
  have meas : ∀ y : ℝ → ℝ≥0∞, Measurable y → AEMeasurable (fun ω => torusSum (invDisorder h)
      Set.univ (fun e ψ => y (branchCoord sg h e) * g (centreOn Finset.univ ω) ψ) ω)
      (noiseLaw l) := fun y hy => by
    have hc : Measurable (branchCoord sg h) := by unfold branchCoord; fun_prop
    exact (aemeasurable_torusSum_field hM MeasurableSet.univ
      (g := fun U e ψ => y (branchCoord sg h e) * g U ψ)
      ((hy.comp (hc.comp (measurable_fst.comp measurable_snd))).mul
        (hg.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
      (fun U e ψ c hc => by rw [hg.phase U ψ c hc])).1
  refine Measurable.ennreal_induction (motive := fun z : ℝ → ℝ≥0∞ =>
    ∫⁻ v, z v * kernelNu (l := l) sg h v g = ENNReal.ofReal ((l * h) ^ 2)⁻¹ *
      ∫⁻ ω, torusSum (invDisorder h) Set.univ (fun e ψ => z (branchCoord sg h e) *
        g (centreOn Finset.univ ω) ψ) ω ∂noiseLaw l) ?_ ?_ ?_ hz
  · intro c s hs
    classical
    have hB := (measurableSet_branchSet_iff hsg hh s).2 hs
    have eL : (fun v => s.indicator (fun _ => c) v * kernelNu (l := l) sg h v g) =
        s.indicator fun v => c * kernelNu sg h v g := by
      funext v
      by_cases hv : v ∈ s <;> simp [hv]
    have eR : ∀ᵐ ω ∂noiseLaw l, torusSum (invDisorder h) Set.univ (fun e ψ =>
          s.indicator (fun _ => c) (branchCoord sg h e) * g (centreOn Finset.univ ω) ψ) ω =
        c * torusSum (invDisorder h) (branchSet sg h s)
          (fun _ ψ => g (centreOn Finset.univ ω) ψ) ω := by
      filter_upwards [frame] with ω hω
      obtain ⟨w, U, hf⟩ := hω
      rw [cols hf, torusSum_eq_frame hf (branchSet sg h s)
        fun _ ψ c hc => hg.phase _ ψ c hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm : w j ∈ branchSet sg h s ↔ branchCoord sg h (w j) ∈ s :=
        mem_branchSet_iff hsg hh s (w j)
      by_cases hj : branchCoord sg h (w j) ∈ s
      · rw [Set.indicator_of_mem hj, ite_eq_left (hm.2 hj)]
      · rw [Set.indicator_of_notMem hj, ite_eq_right (mt hm.1 hj), zero_mul, mul_zero]
    have hA : AEMeasurable (fun ω => torusSum (invDisorder h) (branchSet sg h s)
        (fun _ ψ => g (centreOn Finset.univ ω) ψ) ω) (noiseLaw l) :=
      (aemeasurable_torusSum_field hM hB (g := fun U _ ψ => g U ψ)
        (hg.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        (fun U _ ψ c hc => hg.phase U ψ c hc)).1
    rw [eL, lintegral_indicator hs, lintegral_const_mul c hK, lintegral_kernelNu hsg hh hs hg,
      lintegral_congr_ae eR, lintegral_const_mul'' c hA, mul_left_comm]
  · intro f₁ f₂ _ h1 h2 ih1 ih2
    have eL : (fun v => (f₁ + f₂) v * kernelNu (l := l) sg h v g) =
        fun v => f₁ v * kernelNu sg h v g + f₂ v * kernelNu sg h v g := by
      funext v
      rw [Pi.add_apply, add_mul]
    have eR : ∀ᵐ ω ∂noiseLaw l, torusSum (invDisorder h) Set.univ (fun e ψ =>
          (f₁ + f₂) (branchCoord sg h e) * g (centreOn Finset.univ ω) ψ) ω =
        torusSum (invDisorder h) Set.univ (fun e ψ =>
            f₁ (branchCoord sg h e) * g (centreOn Finset.univ ω) ψ) ω +
          torusSum (invDisorder h) Set.univ (fun e ψ =>
            f₂ (branchCoord sg h e) * g (centreOn Finset.univ ω) ψ) ω := by
      filter_upwards [frame] with ω hω
      obtain ⟨w, U, hf⟩ := hω
      rw [cols hf, cols hf, cols hf, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.add_apply, add_mul]
    rw [eL, lintegral_add_left (f := fun v => f₁ v * kernelNu (l := l) sg h v g) (h1.mul hK),
      ih1, ih2, lintegral_congr_ae eR, lintegral_add_left' (meas f₁ h1), mul_add]
  · intro f hf hmono ih
    have eL : (fun v => (⨆ n, f n v) * kernelNu (l := l) sg h v g) =
        fun v => ⨆ n, f n v * kernelNu sg h v g := by
      funext v
      rw [ENNReal.iSup_mul]
    have eR : ∀ᵐ ω ∂noiseLaw l, torusSum (invDisorder h) Set.univ (fun e ψ =>
          (⨆ n, f n (branchCoord sg h e)) * g (centreOn Finset.univ ω) ψ) ω =
        ⨆ n, torusSum (invDisorder h) Set.univ (fun e ψ =>
          f n (branchCoord sg h e) * g (centreOn Finset.univ ω) ψ) ω := by
      filter_upwards [frame] with ω hω
      obtain ⟨w, U, hfr⟩ := hω
      refine (cols hfr fun x => ⨆ n, f n x).trans ?_
      simp only [cols hfr (f _), ENNReal.iSup_mul]
      exact ENNReal.finsetSum_iSup_of_monotone fun j n m hnm =>
        mul_le_mul' (hmono hnm _) le_rfl
    have mono : ∀ᵐ ω ∂noiseLaw l, Monotone fun n => torusSum (invDisorder h) Set.univ
        (fun e ψ => f n (branchCoord sg h e) * g (centreOn Finset.univ ω) ψ) ω := by
      filter_upwards [frame] with ω hω
      obtain ⟨w, U, hfr⟩ := hω
      intro n m hnm
      simp only [cols hfr (f _)]
      exact Finset.sum_le_sum fun j _ => mul_le_mul' (hmono hnm _) le_rfl
    rw [eL, lintegral_iSup (f := fun n v => f n v * kernelNu (l := l) sg h v g)
        (fun n => (hf n).mul hK) (fun n m hnm v => mul_le_mul' (hmono hnm v) le_rfl),
      lintegral_congr_ae eR, lintegral_iSup' (fun n => meas (f n) (hf n)) mono, ENNReal.mul_iSup]
    exact iSup_congr ih

/-- The marks of the comparison are measurable, and invariant under phases. -/
theorem testMark_spec (sg : ℝ) {h : ℝ} (hh : 0 < h) (X : Finset (Site l)) {z : ℝ → ℝ}
    (hz : Measurable z) {G : Curve → ℝ} (hG : Measurable G) (r : ℕ) :
    (Measurable fun p : ℝ × (Site l → ℂ) => testMark sg h X z G p.1 p.2) ∧
      Measurable (tailMark h X r : (Site l → ℂ) → ℝ≥0∞) ∧
      ∀ e (ψ : Site l → ℂ) (c : ℂ), ‖c‖ = 1 →
        testMark sg h X z G e (c • ψ) = testMark sg h X z G e ψ ∧
        tailMark h X r (c • ψ) = tailMark h X r ψ := by
  have hw := test_weight_meas h X
  have ht : Measurable fun ψ : Site l → ℂ => ENNReal.ofReal (vecOn ψ (tball 0 r)ᶜ) := by
    unfold vecOn
    fun_prop
  refine ⟨?_, hw.mul ht, fun e ψ c hc => ?_⟩
  · have hc : Measurable (branchCoord sg h) := by unfold branchCoord; fun_prop
    exact ((hz.comp (hc.comp measurable_fst)).ennreal_ofReal).mul ((hw.comp measurable_snd).mul
      (hG.comp ((measurable_torusCurve hh).comp measurable_snd)).ennreal_ofReal)
  · have hn : ∀ x, ‖(c • ψ) x‖ = ‖ψ x‖ := fun x => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
    have hW := test_weight_phase h X ψ hc
    have hV : vecOn (c • ψ) (tball 0 r)ᶜ = vecOn ψ (tball 0 r)ᶜ := by simp only [vecOn, hn]
    exact ⟨by simp only [testMark, hW, torusCurve_congr h hn], by simp only [tailMark, hW, hV]⟩

/-- The kernel on `𝒞` against an energy test, with the local weight in place of the factor `s⁻²`,
end of §69.3 [ss:limit:3]: the form in which §69.4 [ss:limit:4] compares two tori. -/
theorem kernel_local_test {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) {z : ℝ → ℝ}
    (hz : Measurable z) {G : Curve → ℝ} (hG : Measurable G) {X : Finset (Site l)}
    (hX : X.Nonempty) :
    ∫⁻ v, ENNReal.ofReal (z v) * ∫⁻ F, ENNReal.ofReal (G F) ∂curveKernel sg h l v =
      ∫⁻ V, torusSum (invDisorder h) Set.univ (testMark sg h X z G) V ∂noiseLaw l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hmk := test_mark (l := l) hh hG.ennreal_ofReal
  have hmk' : IsMark fun (_ : Site l → ℝ) (ψ : Site l → ℂ) =>
      localWeight h X ψ * ENNReal.ofReal (G (torusCurve h ψ)) :=
    ⟨((test_weight_meas h X).comp measurable_snd).mul hmk.meas,
      fun U ψ c hc => by rw [test_weight_phase h X ψ hc, hmk.phase U ψ c hc]⟩
  have hs : ∀ v : ℝ,
      kernelNu (l := l) sg h v (fun _ ψ => ENNReal.ofReal (G (torusCurve h ψ))) =
        ENNReal.ofReal ((l * h) ^ 2) * kernelNu (l := l) sg h v
          (fun _ ψ => localWeight h X ψ * ENNReal.ofReal (G (torusCurve h ψ))) := fun v =>
    ((localWeight_eq hsg hh MeasurableSet.univ hmk
      (fun _ ψ a => by simp only [torusCurve_shift hh]) hX).2 v).symm
  simp only [(curveKernel_spec (l := l) sg hh _).2 _ hG.ennreal_ofReal, hs,
    mul_left_comm (ENNReal.ofReal (z _))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_kernelNu_test hsg hh hz.ennreal_ofReal hmk', ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_inv_cancel₀ (pow_ne_zero 2 (mul_pos hl hh).ne'),
    ENNReal.ofReal_one, one_mul]
  unfold testMark
  rfl

/-- The mean of a bounded real test of the curve under the kernel is the real form of (69.4)
[disp:limit:4], whose derivatives are bounded in §69.3 [ss:limit:3]. -/
theorem integral_curveKernel (sg : ℝ) {h : ℝ} (hh : 0 < h) {G : Curve → ℝ} (hG : Measurable G)
    {B : ℝ} (hB : ∀ F, |G F| ≤ B) (v : ℝ) :
    ∫ F, G F ∂curveKernel sg h l v =
      kernelMean (l := l) sg h (fun _ ψ => G (torusCurve h ψ)) v := by
  obtain ⟨hfin, hspec⟩ := curveKernel_spec (l := l) sg hh v
  have hi : Integrable G (curveKernel sg h l v) :=
    Integrable.of_bound hG.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun F => by rw [Real.norm_eq_abs]; exact hB F)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, hspec _ hG.ennreal_ofReal,
    hspec (fun F => ENNReal.ofReal (-G F)) hG.neg.ennreal_ofReal]
  unfold kernelMean
  rfl

/-- The mean of a test of the curve is smooth in the energy, with the bound `C R^{m+2}` for the
derivative of order `m`, for the kernel of a torus: (69.4) [disp:limit:4]. -/
theorem curveMean_deriv (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (h R : ℝ) (l : ℕ) [NeZero l],
    GapRange h R R l → ∀ sg, IsEdgeSign sg → ∀ G : Curve → ℝ, IsBLTest G →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => ∫ F, G F ∂curveKernel sg h l u) ∧
        ∀ v : ℝ, |v| ≤ R / 2 →
          |iteratedDeriv m (fun u => ∫ F, G F ∂curveKernel sg h l u) v| ≤ C * R ^ (m + 2) := by
  obtain ⟨C, hC, H⟩ := kernelMean_deriv m
  refine ⟨C, hC, fun h R l _ hR sg hsg G hG => ?_⟩
  have hm := hG.lip.continuous.measurable
  have e : (fun u => ∫ F, G F ∂curveKernel sg h l u) =
      kernelMean (l := l) sg h fun _ ψ => G (torusCurve h ψ) :=
    funext fun u => integral_curveKernel sg hR.h_pos hm hG.bound u
  have := H h R l hR sg hsg _ (test_mark hR.h_pos hm) 1 fun _ _ => hG.bound _
  simpa only [e, mul_one] using this

end AndersonEdge
