module

public import AndersonEdge.Cumul.Spectral
public import AndersonEdge.Heat.Count
public import AndersonEdge.Heat.Tail

/-!
# Cumulative counts and the mean of a local trace

The cumulative count `F_{h,L}(v)` of §74 [pow:sec] per unit scaled area on a torus and on the plane,
its a priori bounds, and the mean of the trace of the spectral projection over a set of sites.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- `F_{h,L}(v)` of §74 [pow:sec]: the mean number of eigenvalues of `h⁻²(B_h - sg H)` up to `v` per
unit scaled area; on the plane `h⁻²` times the expected local spectral measure. -/
def cumCount (X : Space) (sg h v : ℝ) : ℝ≥0∞ := edgeTotal X sg h ((Set.Iic v).indicator 1)

/-- The cumulative count is the distribution function of a finite measure without atoms of mass at
most `h⁻²`. -/
private theorem local_measure (X : Space) {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ v, cumCount X sg h v = μ (Set.Iic v)) ∧
      μ Set.univ ≤ ENNReal.ofReal (invDisorder h) ∧ μ ≪ volume := by
  obtain ⟨μ, h1, h2, h3⟩ := edgeTotal_measure X hsg hh
  refine ⟨μ, ⟨h2.trans_lt ENNReal.ofReal_lt_top⟩, fun v => ?_, h2, h3⟩
  rw [cumCount, h1 _ (measurable_one.indicator measurableSet_Iic),
    lintegral_indicator_one measurableSet_Iic]

/-- The cumulative count increases with the level and is at most the total mass `h⁻²`; a shift of
the level has no jump, §74 [pow:sec]. -/
theorem cumCount_mono (X : Space) {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) :
    Monotone (cumCount X sg h) ∧ Continuous (cumCount X sg h) ∧
      ∀ v, cumCount X sg h v ≤ ENNReal.ofReal (invDisorder h) := by
  obtain ⟨μ, hμ, h1, h2, h3⟩ := local_measure X hsg hh
  refine ⟨fun a b hab => ?_, continuous_iff_continuousAt.2 fun v => ?_, fun v => ?_⟩
  · rw [h1, h1]
    exact measure_mono (Set.Iic_subset_Iic.2 hab)
  · have e : ∀ w, cumCount X sg h w = ∫⁻ x, (Set.Iic w).indicator (1 : ℝ → ℝ≥0∞) x ∂μ :=
      fun w => by rw [h1, lintegral_indicator_one measurableSet_Iic]
    rw [ContinuousAt, e v]
    refine Tendsto.congr (fun w => (e w).symm) ?_
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun w => measurable_one.indicator measurableSet_Iic)
      (Eventually.of_forall fun w => ae_of_all _ fun x => Set.indicator_le_self' (by simp) x)
      (by simp) ?_
    have h4 : ∀ᵐ x ∂μ, x ≠ v := h3.ae_le (compl_mem_ae_iff.2 (measure_singleton v))
    filter_upwards [h4] with x hx
    rcases lt_or_gt_of_ne hx with h5 | h5
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [lt_mem_nhds h5] with w hw
      rw [Set.indicator_of_mem (Set.mem_Iic.2 h5.le), Set.indicator_of_mem (Set.mem_Iic.2 hw.le)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [gt_mem_nhds h5] with w hw
      rw [Set.indicator_of_notMem (fun h => absurd (Set.mem_Iic.1 h) (not_le.2 h5)),
        Set.indicator_of_notMem (fun h => absurd (Set.mem_Iic.1 h) (not_le.2 hw))]
  · rw [h1]
    exact (measure_mono (Set.subset_univ _)).trans h2

/-- On a torus `F_{h,L}(v)` is the mean of the count with multiplicity, §74 [pow:sec]. -/
theorem cumCount_torus {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (v : ℝ) :
    cumCount (Space.torus l (NeZero.pos l)) sg h v = ENNReal.ofReal (((l * h) ^ 2)⁻¹) *
      ∫⁻ V, (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) v : ℝ≥0∞)
        ∂noiseLaw l := by
  rw [cumCount, edgeTotal_torus (NeZero.pos l) hsg hh (measurable_one.indicator measurableSet_Iic)]
  refine congrArg _ (lintegral_congr fun V => ?_)
  rw [specCount, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Set.indicator_apply]

/-- An eigenframe of `H(ω)` is an eigenframe of `K` at the sample `sg ω`. -/
private theorem local_frame {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {ω v : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    (hU : hamiltonian (invDisorder h) ω * U = U * Matrix.diagonal fun j => (v j : ℂ)) :
    (torusK sg h (h ^ 2)⁻¹ (shiftedEdge h) fun x => sg * ω x) * U =
      U * Matrix.diagonal fun j => (edgeCoord sg h (v j) : ℂ) := by
  have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hs' : (sg : ℂ) * sg = 1 := by exact_mod_cast hs
  have hB : shiftedEdge h = sg * (sg * shiftedEdge h) := by rw [← mul_assoc, hs, one_mul]
  have hω : (fun x => sg * (sg * ω x)) = ω := by
    funext x
    rw [← mul_assoc, hs, one_mul]
  have hK : (torusK sg h (h ^ 2)⁻¹ (shiftedEdge h) fun x => sg * ω x) =
      ((-((h ^ 2)⁻¹ * sg) : ℝ) : ℂ) • pencil (invDisorder h) (sg * shiftedEdge h) ω := by
    have e := torusK_eq_pencil hsg hh (h ^ 2)⁻¹ (sg * shiftedEdge h) fun x => sg * ω x
    rwa [← hB, hω] at e
  rw [hK, pencil, Matrix.smul_mul, Matrix.sub_mul, hU, Matrix.smul_mul, Matrix.one_mul]
  ext x j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, smul_eq_mul, edgeCoord,
    invDisorder]
  push_cast
  linear_combination ((h : ℂ) ^ 2)⁻¹ * U x j * shiftedEdge h * hs'

/-- The disorder `h⁻²` is positive. -/
private theorem local_disorder {h : ℝ} (hh : 0 < h) : 0 < invDisorder h := by
  unfold invDisorder
  positivity

/-- The count and the entries of the projection through the sums over states of the model. -/
private theorem local_link {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    (I : Set ℝ) :
    ∀ᵐ ω ∂noiseLaw l,
      (specIn (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) fun x => sg * ω x) I : ℝ≥0∞) =
        torusSum (invDisorder h) (edgeCoord sg h ⁻¹' I) (fun _ _ => 1) ω ∧
      ∀ x, ENNReal.ofReal (specMass
        (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) fun x => sg * ω x) I x) =
          torusSum (invDisorder h) (edgeCoord sg h ⁻¹' I) (fun _ ψ => ‖ψ x‖ₑ ^ 2 * 1) ω := by
  classical
  filter_upwards [Anderson2D.ae_exists_simpleFrame (l := l) (local_disorder hh)] with ω ⟨v, U, hvU⟩
  have hF : simpleFrame (invDisorder h) ω v U := hvU
  obtain ⟨h1, h2⟩ := spec_frame (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h)
    fun x => sg * ω x) hF.2.1 (local_frame hsg hh hF.2.2) I
  constructor
  · rw [h1, torusSum_eq_frame hF _ fun _ _ _ _ => rfl, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Set.mem_preimage]
  · intro x
    rw [h2, torusSum_eq_frame hF _ fun _ ψ c hc => by simp [← ofReal_norm, hc],
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Set.mem_preimage, mul_one]
    split_ifs
    · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · rfl

/-- The sums over states with the two weights are a.e. measurable. -/
private theorem local_sum_meas {l : ℕ} [NeZero l] {sg h : ℝ} (hh : 0 < h) {I : Set ℝ}
    (hI : MeasurableSet I) :
    AEMeasurable (torusSum (l := l) (invDisorder h) (edgeCoord sg h ⁻¹' I) fun _ _ => 1)
        (noiseLaw l) ∧
      ∀ x : Site l, AEMeasurable (torusSum (l := l) (invDisorder h) (edgeCoord sg h ⁻¹' I)
        fun _ ψ => ‖ψ x‖ₑ ^ 2 * 1) (noiseLaw l) := by
  have hc : Measurable (edgeCoord sg h) := by
    unfold edgeCoord
    fun_prop
  refine ⟨aemeasurable_torusSum (local_disorder hh) (hc hI) measurable_const fun _ _ _ _ => rfl,
    fun x => aemeasurable_torusSum (local_disorder hh) (hc hI) (by fun_prop) fun _ ψ c hc' => ?_⟩
  simp [← ofReal_norm, hc']

/-- A function of the field has the measurability and the mean of the same function of the field
times the sign. -/
private theorem local_sign_mean {l : ℕ} [NeZero l] {sg : ℝ} (hsg : IsEdgeSign sg)
    {F G : (Site l → ℝ) → ℝ≥0∞} (hG : AEMeasurable G (noiseLaw l))
    (h : ∀ᵐ ω ∂noiseLaw l, F (fun x => sg * ω x) = G ω) :
    AEMeasurable F (noiseLaw l) ∧ ∫⁻ V, F V ∂noiseLaw l = ∫⁻ ω, G ω ∂noiseLaw l := by
  have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hp := noiseLaw_sign (l := l) hsg
  have h1 : ∀ᵐ V ∂noiseLaw l, F V = G fun x => sg * V x := by
    filter_upwards [hp.quasiMeasurePreserving.ae h] with V hV
    have e : (fun x => sg * (sg * V x)) = V := by
      funext x
      rw [← mul_assoc, hs, one_mul]
    rwa [e] at hV
  have h2 : AEMeasurable G (Measure.map (fun (V : Site l → ℝ) x => sg * V x) (noiseLaw l)) := by
    rwa [hp.map_eq]
  refine ⟨(hG.comp_quasiMeasurePreserving hp.quasiMeasurePreserving).congr
    (h1.mono fun _ h => h.symm), ?_⟩
  rw [lintegral_congr_ae h1, ← lintegral_map' h2 hp.measurable.aemeasurable, hp.map_eq]

/-- The count and the entries of the projection are measurable in the field, §74 [pow:sec]. -/
theorem specMass_aemeasurable {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {I : Set ℝ} (hI : MeasurableSet I) :
    AEMeasurable (fun V : Site l → ℝ =>
        (specIn (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) V) I : ℝ≥0∞)) (noiseLaw l) ∧
      ∀ x, AEMeasurable (fun V : Site l → ℝ => ENNReal.ofReal
        (specMass (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) V) I x)) (noiseLaw l) := by
  exact ⟨(local_sign_mean (F := fun V => (specIn (torusK_isHermitian sg h (h ^ 2)⁻¹
      (shiftedEdge h) V) I : ℝ≥0∞)) hsg (local_sum_meas (l := l) (sg := sg) hh hI).1
      ((local_link hsg hh I).mono fun _ h => h.1)).1,
    fun x => (local_sign_mean hsg ((local_sum_meas (sg := sg) hh hI).2 x)
      ((local_link hsg hh I).mono fun _ h => h.2 x)).1⟩

/-- By stationarity the mean of `P(x, x)` is the mean count per site, §74 [pow:sec]. -/
theorem specMass_mean {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {I : Set ℝ} (hI : MeasurableSet I) (x : Site l) :
    ∫⁻ V, ENNReal.ofReal (specMass (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) V) I x)
        ∂noiseLaw l =
      ENNReal.ofReal (((l : ℝ) ^ 2)⁻¹) * ∫⁻ V,
        (specIn (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) I : ℝ≥0∞)
          ∂noiseLaw l := by
  have hc : Measurable (edgeCoord sg h) := by
    unfold edgeCoord
    fun_prop
  rw [(local_sign_mean hsg ((local_sum_meas (sg := sg) hh hI).2 x)
      ((local_link hsg hh I).mono fun _ h => h.2 x)).2,
    (local_sign_mean (F := fun V => (specIn (torusK_isHermitian sg h (h ^ 2)⁻¹
      (shiftedEdge h) V) I : ℝ≥0∞)) hsg (local_sum_meas (l := l) (sg := sg) hh hI).1
      ((local_link hsg hh I).mono fun _ h => h.1)).2,
    lintegral_torusSum_site (local_disorder hh) (hc hI) measurable_const (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) x]
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  rw [ENNReal.div_eq_inv_mul, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow hl.le, ENNReal.ofReal_natCast]

/-- A torus of scaled side at least four has at least `2⌈1/h⌉` sites on a side. -/
private theorem local_len_le {l : ℕ} {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hl : 4 ≤ l * h) :
    2 * formLen h ≤ l := by
  have h2 : (formLen h : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : 1 ≤ 1 / h := by
    rw [le_div_iff₀ hh]
    linarith
  have h4 : 4 * (1 / h) ≤ l := by
    rw [mul_one_div, div_le_iff₀ hh]
    exact hl
  have : (2 * formLen h : ℝ) ≤ l := by linarith
  exact_mod_cast this

/-- The mean trace of the projection on `[-a, v]` over a collar `Γ`, per unit scaled area, is at
most `C (1 + v)` times the fraction of `Γ`, §74 [pow:sec]. -/
theorem collar_mean : ∃ C : ℝ, 0 < C ∧ ∀ sg h : ℝ, IsEdgeSign sg → 0 < h → h ≤ 1 →
    ∀ (l : ℕ) [NeZero l], 4 ≤ l * h → ∀ (Γ : Finset (Site l)) (a v : ℝ), 0 ≤ v →
      ENNReal.ofReal (((l * h) ^ 2)⁻¹) * ∫⁻ V, ∑ x ∈ Γ, ENNReal.ofReal (specMass
          (torusK_isHermitian sg h (h ^ 2)⁻¹ (shiftedEdge h) V) (Set.Icc (-a) v) x) ∂noiseLaw l ≤
        ENNReal.ofReal (C * (1 + v) * (Γ.card / (l : ℝ) ^ 2)) := by
  obtain ⟨C, hC, h1⟩ := edgeTotal_count_le
  refine ⟨C, hC, fun sg h hsg hh hh1 l _ hl Γ a v hv => ?_⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  rw [lintegral_finsetSum' _ fun x _ =>
    (specMass_aemeasurable (l := l) hsg hh measurableSet_Icc).2 x]
  simp only [specMass_mean hsg hh measurableSet_Icc, Finset.sum_const, nsmul_eq_mul]
  have h2 : ENNReal.ofReal (((l * h) ^ 2)⁻¹) * ∫⁻ V : Site l → ℝ, (specIn (torusK_isHermitian
      sg h (h ^ 2)⁻¹ (shiftedEdge h) V) (Set.Icc (-a) v) : ℝ≥0∞) ∂noiseLaw l ≤
        ENNReal.ofReal (C * (1 + v)) := by
    refine le_trans (mul_le_mul_right (lintegral_mono fun V => ?_) _)
      ((cumCount_torus (l := l) hsg hh v).symm.trans_le (h1 sg h hsg hh hh1 l (NeZero.pos l)
        (local_len_le hh hh1 hl) v hv))
    exact Nat.cast_le.2 (specCount_split _ a v).2.1
  rw [mul_left_comm, mul_left_comm _ (ENNReal.ofReal (((l : ℝ) ^ 2)⁻¹))]
  refine (mul_le_mul_right (mul_le_mul_right h2 _) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine congrArg ENNReal.ofReal ?_
  field_simp

/-- (9.3) [disp:density:3] in the form of §74 [pow:sec]: the mean count up to `-s` is `O(e^{-cs})`,
the mean count up to `v` is `O(1 + v)`, and the count up to `v` divided by the scaled area has
second moment `O((1 + v)²)`, on every torus of scaled side at least `r₀` and for both signs. -/
theorem cumCount_apriori : ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 4 ≤ r₀ ∧ ∀ sg h : ℝ, IsEdgeSign sg →
    0 < h → h ≤ 1 → ∀ (l : ℕ) [NeZero l], r₀ ≤ l * h →
      (∀ s : ℝ, 1 ≤ s → cumCount (Space.torus l (NeZero.pos l)) sg h (-s) ≤
        ENNReal.ofReal (C * Real.exp (-(c * s)))) ∧
      ∀ v : ℝ, 0 ≤ v →
        cumCount (Space.torus l (NeZero.pos l)) sg h v ≤ ENNReal.ofReal (C * (1 + v)) ∧
        ∫⁻ V, (specCount (torusK_isHermitian (l := l) sg h (h ^ 2)⁻¹ (shiftedEdge h) V) v :
          ℝ≥0∞) ^ 2 ∂noiseLaw l ≤ ENNReal.ofReal (C * ((1 + v) * (l * h) ^ 2) ^ 2) := by
  obtain ⟨c, C₁, r₁, hc, hC₁, h1⟩ := edgeTotal_tail_le
  obtain ⟨C₂, hC₂, h2⟩ := edgeTotal_count_le
  obtain ⟨C₃, h3⟩ := torusCount_moment
  have hm : ∀ x ∈ ({C₁, C₂, C₃ 2} : Finset ℝ), x ≤ max C₁ (max C₂ (C₃ 2)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  set C := max C₁ (max C₂ (C₃ 2)) with hC
  refine ⟨c, C, max 4 r₁, hc, hC₁.trans_le (hm _ (by simp)), le_max_left _ _, ?_⟩
  intro sg h hsg hh hh1 l _ hl
  have hl4 := (le_max_left _ _).trans hl
  have hlen := local_len_le hh hh1 hl4
  refine ⟨fun s hs => (h1 sg h hsg hh hh1 l (NeZero.pos l) ((le_max_right _ _).trans hl) s hs).trans
    (ENNReal.ofReal_le_ofReal (by gcongr; exact hm _ (by simp))), fun v hv => ⟨?_, ?_⟩⟩
  · exact (h2 sg h hsg hh hh1 l (NeZero.pos l) hlen v hv).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact hm _ (by simp)))
  · exact (h3 sg h hsg hh hh1 l hlen v hv 2).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact hm _ (by simp)))

/-- The cutoff that is one on `(-∞, a]`, zero on `[a + d, ∞)` and linear between. -/
private theorem local_ramp {a d : ℝ} (hd : 0 < d) (x : ℝ) :
    max 0 (min 1 ((a + d - x) / d)) ≤ 1 ∧
      (x ≤ a → max 0 (min 1 ((a + d - x) / d)) = 1) ∧
        (a + d ≤ x → max 0 (min 1 ((a + d - x) / d)) = 0) := by
  refine ⟨max_le zero_le_one (min_le_left _ _), fun h => ?_, fun h => ?_⟩
  · have : 1 ≤ (a + d - x) / d := by
      rw [le_div_iff₀ hd]
      linarith
    rw [min_eq_left this, max_eq_right zero_le_one]
  · have : (a + d - x) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [max_eq_left ((min_le_right _ _).trans this)]

/-- Exhaustion at a fixed mesh: the cumulative counts of tori of growing side tend to that of the
plane at every level, §74 [pow:sec]. -/
theorem cumCount_tendsto {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (v : ℝ) :
    Tendsto (fun n : ℕ => cumCount (Space.torus (n + 1) n.succ_pos) sg h v) atTop
      (𝓝 (cumCount Space.plane sg h v)) := by
  -- A continuous test between two half lines.
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → BoundedContinuousFunction ℝ NNReal, ∀ a d x,
      (f a d x : ℝ≥0∞) = ENNReal.ofReal (max 0 (min 1 ((a + d - x) / d))) := by
    refine ⟨fun a d => (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => max 0 (min 1 ((a + d - x) / d))) (by fun_prop) 1 fun x => ?_).nnrealPart,
      fun a d x => ?_⟩
    · rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    · rw [BoundedContinuousFunction.nnrealPart_coeFn_eq]
      simp [ENNReal.ofReal]
  have low : ∀ (X : Space) (a d : ℝ), 0 < d →
      cumCount X sg h a ≤ edgeTotal X sg h (fun x => f a d x) ∧
        edgeTotal X sg h (fun x => f a d x) ≤ cumCount X sg h (a + d) := by
    intro X a d hd
    obtain ⟨μ, h1, -, -⟩ := edgeTotal_measure X hsg hh
    have m1 : Measurable fun x => (f a d x : ℝ≥0∞) :=
      (f a d).continuous.measurable.coe_nnreal_ennreal
    rw [cumCount, cumCount, h1 _ (measurable_one.indicator measurableSet_Iic), h1 _ m1,
      h1 _ (measurable_one.indicator measurableSet_Iic)]
    constructor
    · refine lintegral_mono fun x => ?_
      by_cases hx : x ≤ a
      · rw [hf, (local_ramp hd x).2.1 hx, ENNReal.ofReal_one]
        exact Set.indicator_le_self' (by simp) x
      · rw [Set.indicator_of_notMem (by simpa using hx)]
        exact zero_le
    · refine lintegral_mono fun x => ?_
      by_cases hx : x ≤ a + d
      · rw [Set.indicator_of_mem (Set.mem_Iic.2 hx), hf, Pi.one_apply, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (local_ramp hd x).1
      · rw [hf, (local_ramp hd x).2.2 (not_le.1 hx).le, ENNReal.ofReal_zero]
        exact zero_le
  have hcont := ((cumCount_mono Space.plane hsg hh).2.1).tendsto v
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨d, hd, h1⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds ha))
    have h2 : a < cumCount Space.plane sg h (v - d / 2) := h1 (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have h3 := h2.trans_le (low Space.plane (v - d / 2) (d / 2) (by linarith)).1
    filter_upwards [(edgeTotal_tendsto hsg hh (f (v - d / 2) (d / 2))).eventually
      (lt_mem_nhds h3)] with n hn
    have h4 := hn.trans_le (low (Space.torus (n + 1) n.succ_pos) (v - d / 2) (d / 2)
      (by linarith)).2
    rwa [sub_add_cancel] at h4
  · obtain ⟨d, hd, h1⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (gt_mem_nhds ha))
    have h2 : cumCount Space.plane sg h (v + d / 2) < a := h1 (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have h3 := (low Space.plane v (d / 2) (by linarith)).2.trans_lt h2
    filter_upwards [(edgeTotal_tendsto hsg hh (f v (d / 2))).eventually
      (gt_mem_nhds h3)] with n hn
    exact (low (Space.torus (n + 1) n.succ_pos) v (d / 2) (by linarith)).1.trans_lt hn

end AndersonEdge
